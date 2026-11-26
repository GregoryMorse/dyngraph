module
public import StoredPrefix
public import IndexedUpdate

@[expose] public section

/-! One stored cut/correct/resume program, including actual draining,
node/index editing, ordered row splicing and partition seeding. Its selected
charge includes these stages and continuation. Input enumeration, adjacency
maintenance, auxiliary stores and physical dictionary costs remain separate. -/
namespace DynamicLexBFS.StoredUpdate
open History Completion CertificateHeap IndexedCost
variable {α : Type} [DecidableEq α]

def start (boundary : CutPartition.Output α) (position : α → Option Nat) (T : Nat) : LeafMachine.State α :=
  ⟨boundary.state,PrefixVisited.prefixFlag position T,boundary.done⟩

omit [DecidableEq α] in
theorem start_model (boundary : CutPartition.Output α) (position : α → Option Nat) (T : Nat)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α) (seen : List α) (h : Tree α)
    (hm : CertificateMachine.Model boundary.state cells order shape)
    (hd : CertificateLeafMap.Rep boundary.done shape) (he : interpret cells shape = h)
    (hQ : order.map cells = fringe (interpret cells shape))
    (hs : IndexedReach.Seen (PrefixVisited.prefixFlag position T) seen) :
    LeafMachine.Model (start boundary position T) seen h := by
  refine ⟨⟨cells,order,hm.partition,?_,hs,hm.positive,?_⟩,⟨cells,order,shape,hm,?_,hd⟩⟩
  · rw [hQ,he]
    exact IndexedRefinement.cellwise_refl _
  · intro c hc
    exact hm.slotBound c (hm.active c hc)
  · rw [he]
    exact Equiv.refl _

def update (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (shape : Shape α) (T : Nat) (hv : CertificateRecord.Valid state.certificate shape)
    (he : CertificateFootprint.Exact state.certificate shape) (input : List α)
    (ins : Bool) (pivot y r : α) (position : α → Option Nat) (succ pred : α → List α)
    (fuel : Nat) : LeafCompletion.Result α :=
  let repaired := StoredBoundary.correct state done shape T hv he input ins pivot y
  let continued := LeafCompletion.finish succ pred r fuel (T+1) (start repaired position T)
  ⟨continued.suffix,continued.state,repaired.charge+continued.charge+3⟩

theorem update_correct_cost (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre suffix input : List α) (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α) (position : α → Option Nat)
    (succ pred : α → List α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot])
    (ha : E pivot y = !ins) (ho : RootedOrder E r V (pre ++ pivot :: suffix))
    (hh : Equiv (interpret cells shape) (run E 1 (pre ++ pivot :: suffix) (Size.initial r V)))
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre ++ pivot :: suffix))
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hclosed : Closed (Dynamic.update ins E pivot y) V) :
    let T := pre.length+1
    let kept := pre ++ [pivot]
    let Enew := Dynamic.update ins E pivot y
    let repairedHistory := Dynamic.amend ins pivot y T (cut T (interpret cells shape))
    let out := update state done shape T hm.certificate hm.footprint input ins pivot y r position succ pred V.length
    RootedOrder Enew r V (kept ++ out.suffix) ∧
    Terminal Enew r (kept ++ out.suffix) (run Enew (T+1) out.suffix repairedHistory) ∧
    LeafMachine.Model out.state (kept ++ out.suffix) (run Enew (T+1) out.suffix repairedHistory) ∧
    (∃ newCells newOrder newShape, CertificateMachine.Model out.state.base newCells newOrder newShape ∧
      Equiv (interpret newCells newShape) (run Enew 1 (kept ++ out.suffix) (Size.initial r V)) ∧
      CertificateLeafMap.Rep out.state.done newShape ∧
      (CertificateFootprint.allocated out.state.base.certificate).length ≤ 2*(V.length+Size.arcs Enew V)+3) ∧
    out.charge ≤ 50*mass (fun v => (succ v).length) (remaining V kept) +
      2*mass (fun v => (pred v).length) (remaining V kept)+135*(remaining V kept).length +
      16*EventCharge.laterEvents T (interpret cells shape)+102 := by
  let T := pre.length+1
  let kept := pre ++ [pivot]
  let Enew := Dynamic.update ins E pivot y
  let history := Dynamic.amend ins pivot y T (cut T (interpret cells shape))
  let repaired := StoredBoundary.correct state done shape T hm.certificate hm.footprint input ins pivot y
  have hv : Execution.Valid E r [] 1 (kept ++ suffix) (Size.initial r V) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using ho.2.2.2
  have he : Equiv (interpret cells shape) (run E 1 (kept ++ suffix) (Size.initial r V)) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hh
  have hcut := StoredPrefix.cut_remaining E r V kept suffix (interpret cells shape) hr hn (by simp [kept]) hv he
  have hlen : kept.length = T := by simp only [kept,T,List.length_append,List.length_singleton]
  rw [hlen] at hcut
  have hactive : y ∈ (fringe (cut T (interpret cells shape))).flatten :=
    hcut.mem_iff.mpr ((mem_remaining V kept y).mpr ⟨hy,hkeep⟩)
  have hb := StoredBoundary.correct_cost ins E r pivot y V pre suffix input state done cells order shape
    hm hd hr hn ho.2.2.2 hh hi hactive ha
  obtain ⟨newCells,newShape,newOrder,hmodel,hdone,hhistory,horder⟩ := hb.1
  have hseen := IndexedUpdate.prefix_index_seen position pre pivot suffix hp ho.2.1
  have hstart : LeafMachine.Model (start repaired position T) kept history :=
    start_model repaired position T newCells newOrder newShape kept history hmodel hdone hhistory horder hseen
  have hx : pivot ∉ pre := by
    intro hmem
    have hunique := List.nodup_append.mp ho.2.1
    exact hunique.2.2 pivot hmem pivot (by simp) rfl
  have hpre := ((valid_append E r [] kept suffix 1 (Size.initial r V)).mp hv).1
  have hnew := Execution.valid_through_tail ins E r pivot y pre [] 1 (Size.initial r V) hx (by simp) hpre
  have hprefix := CellUpdate.corrected_equiv_prefix ins E r pivot y V pre suffix (interpret cells shape) hr hn hx ha hh
  have hfinish := LeafFinish.complete_prefix_correct_cost Enew succ pred r V kept history (start repaired position T)
    hsucc hsn hpred hclosed hr hn (by simp [kept]) hnew hprefix hstart
  have hclock : 1+kept.length = T+1 := by omega
  dsimp only at hfinish
  rw [hclock] at hfinish
  have hmembers := StoredCutRestore.recorded_members E r V kept suffix state cells order shape hm hr hn hv he
  rw [StoredCut.cutCells_fringe,hlen,← hi] at hmembers
  have hsize : input.length = (remaining V kept).length := by
    rw [← hmembers]
    exact hcut.length_eq
  refine ⟨hfinish.1,hfinish.2.1,hfinish.2.2.1,hfinish.2.2.2.1,?_⟩
  have hboundary := hb.2
  rw [hsize] at hboundary
  have hcontinued := hfinish.2.2.2.2
  change repaired.charge+(LeafCompletion.finish succ pred r V.length (T+1) (start repaired position T)).charge+3 ≤
    50*mass (fun v => (succ v).length) (remaining V kept)+2*mass (fun v => (pred v).length) (remaining V kept)+
      135*(remaining V kept).length+16*EventCharge.laterEvents T (interpret cells shape)+102
  change repaired.charge ≤ 90*(remaining V kept).length+16*EventCharge.laterEvents T (interpret cells shape)+93 at hboundary
  omega

end DynamicLexBFS.StoredUpdate
