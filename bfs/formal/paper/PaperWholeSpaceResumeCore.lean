module
public import PaperWholeSpaceResumeCall

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Instantiate the continuation on
the SAME computed correction and edited graph used by the stored-order call.
The graph model derives full adjacency masses; no degree/visit/cost budget
is supplied. This remains a cumulative temporary-allocation dependency. -/
namespace DynamicLexBFS.PaperWholeSpaceResumeCore
open History Completion CertificateHeap IndexedCost PaperWholeSpaceResumeCall

theorem source_bound (source : OrderCore.State Nat) (supported : StoredExecutable.Supported source.machine.base)
    (ins : Bool) (pivot y r : Nat) (succ pred : Nat → List Nat) :
    allocated source supported ins pivot y r succ pred≤128*((OrderUpdate.update source supported ins pivot y r succ pred).charge+1) := by
  let T:=(source.globalOrder.position pivot).getD 0
  let input:=(StoredEnumeration.build source.globalOrder source.machine pivot (source.registered+1)).input
  let repaired:=StoredExecutable.correct source.machine.base source.machine.done T supported input ins pivot y
  let continued:=LeafCompletion.finish succ pred r source.registered (T+1)
    (StoredUpdate.start repaired source.globalOrder.position T)
  have actual:=PaperWholeSpaceResumeBound.finish_bound succ pred r source.registered (T+1)
    (StoredUpdate.start repaired source.globalOrder.position T)
  have first : continued.charge≤(StoredExecutable.update source.machine.base source.machine.done T supported input
      ins pivot y r source.globalOrder.position succ pred source.registered).charge:=by
    change continued.charge≤repaired.charge+continued.charge+3
    omega
  have second : (StoredExecutable.update source.machine.base source.machine.done T supported input
      ins pivot y r source.globalOrder.position succ pred source.registered).charge≤
      (OrderUpdate.update source supported ins pivot y r succ pred).charge:=by
    let gathered:=StoredEnumeration.build source.globalOrder source.machine pivot (source.registered+1)
    let changed:=StoredExecutable.update source.machine.base source.machine.done T supported input
      ins pivot y r source.globalOrder.position succ pred source.registered
    change changed.charge≤gathered.charge+changed.charge+
      (GlobalOrder.replace source.globalOrder pivot gathered.oldSuffix changed.suffix).2+4
    omega
  exact Nat.le_trans actual (Nat.mul_le_mul_left 128 (Nat.add_le_add_right (Nat.le_trans first second) 1))

theorem normalize_polynomial (vertices arcs : Nat) :
    128*(50*arcs+2*arcs+16*arcs+170*vertices+123+1)≤32768*(vertices+arcs+1) := by
  omega

theorem normalize (words charge outgoing incoming oldWeight remaining vertices arcs : Nat)
    (allocation : words≤128*(charge+1))
    (cost : charge≤50*outgoing+2*incoming+16*oldWeight+170*remaining+123)
    (outBound : outgoing≤arcs) (inBound : incoming≤arcs)
    (oldBound : oldWeight≤outgoing) (count : remaining≤vertices) :
    words≤32768*(vertices+arcs+1) := by
  have chargeBound : charge≤50*arcs+2*arcs+16*arcs+170*vertices+123:=
    Nat.le_trans cost (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 50 outBound) (Nat.mul_le_mul_left 2 inBound))
        (Nat.mul_le_mul_left 16 (Nat.le_trans oldBound outBound)))
      (Nat.mul_le_mul_left 170 count)) 123)
  exact Nat.le_trans allocation (Nat.le_trans (Nat.mul_le_mul_left 128 (Nat.add_le_add_right chargeBound 1))
    (normalize_polynomial vertices arcs))

theorem bound (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat) (V pre post : List Nat)
    (source : OrderCore.State Nat) (supported : StoredExecutable.Supported source.machine.base)
    (model : OrderCore.Model E r V (pre++pivot::post) source)
    (root : r∈V) (unique : V.Nodup) (target : y∈V) (keep : y∉pre++[pivot]) (changed : E pivot y= !ins)
    (graph : PaperGraphIndex.State Nat) (graphModel : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (support : PaperGraphSupport.Support (Dynamic.update ins E pivot y) V) :
    allocated source supported ins pivot y r (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming)≤32768*(PaperTimeClausesModel.graphSize (Dynamic.update ins E pivot y) V+1) := by
  let Enew:=Dynamic.update ins E pivot y
  let succ:=PaperFirstHitPass.neighbors graph.outgoing
  let pred:=PaperFirstHitPass.neighbors graph.incoming
  let U:=remaining V (pre++[pivot])
  have inputs:=PaperGraphRead.row_inputs graph Enew graphModel
  have cost:=(OrderUpdate.update_correct_cost ins E r pivot y V pre post source supported succ pred model
    root unique target keep changed inputs.1 inputs.2.1 inputs.2.2
    (PaperGraphSupport.support_closed Enew V support)).2.2
  have rows:=PaperTimeClausesDegrees.row_masses Enew V graph graphModel support unique
  have outBound : mass (fun v => (succ v).length) U≤Size.arcs Enew V:=by
    have filtered:=filter_mass_le (fun v => (succ v).length) (fun v => !(pre++[pivot]).contains v) V
    change mass (fun v => (succ v).length) U≤mass (fun v => (succ v).length) V at filtered
    rw [rows.1] at filtered
    exact filtered
  have inBound : mass (fun v => (pred v).length) U≤Size.arcs Enew V:=by
    have filtered:=filter_mass_le (fun v => (pred v).length) (fun v => !(pre++[pivot]).contains v) V
    change mass (fun v => (pred v).length) U≤mass (fun v => (pred v).length) V at filtered
    rw [rows.2] at filtered
    exact filtered
  have oldBound:=PaperDegrees.remaining_weight_le_successor_mass ins E pivot y V pre succ unique inputs.1
  have count : U.length≤V.length:=List.length_filter_le _ _
  have actual:=source_bound source supported ins pivot y r succ pred
  change allocated source supported ins pivot y r succ pred≤32768*(V.length+Size.arcs Enew V+1)
  exact normalize _ _ _ _ _ _ _ _ actual cost outBound inBound oldBound count

theorem cut_correct_resume (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat) (V pre post : List Nat)
    (source : OrderCore.State Nat) (supported : StoredExecutable.Supported source.machine.base)
    (model : OrderCore.Model E r V (pre++pivot::post) source)
    (root : r∈V) (unique : V.Nodup) (closed : Closed E V)
    (target : y∈V) (keep : y∉pre++[pivot]) (changed : E pivot y= !ins)
    (graph : PaperGraphIndex.State Nat) (graphModel : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (support : PaperGraphSupport.Support (Dynamic.update ins E pivot y) V) :
    let cutoff:=(source.globalOrder.position pivot).getD 0
    let input:=(StoredEnumeration.build source.globalOrder source.machine pivot (source.registered+1)).input
    ∀ point,point∈PaperWholeSpacePrepare.points source.machine.base source.machine.done cutoff supported input →
      point+PaperWholeSpaceCorrection.words source.machine.base source.machine.done cutoff supported input ins pivot y+
        allocated source supported ins pivot y r (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming)≤
          262144*(PaperTimeClausesModel.graphSize E V+PaperTimeClausesModel.graphSize (Dynamic.update ins E pivot y) V+1) := by
  have prepared:=PaperWholeSpaceCorrectionCore.preparation_and_correction ins E r pivot y V pre post source model
    root unique closed target keep changed supported
  have resumed:=bound ins E r pivot y V pre post source supported model root unique target keep changed graph graphModel support
  dsimp only at prepared ⊢
  intro point member
  have first:=prepared point member
  omega

end DynamicLexBFS.PaperWholeSpaceResumeCore
