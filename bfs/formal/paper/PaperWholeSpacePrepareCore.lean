module
public import PaperWholeSpacePrepareBound

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Instantiate preparation scratch
on the actual stored-order caller, with its computed cutoff and enumeration.
All domains and event/node/input counts follow from the OLD maintained model. -/
namespace DynamicLexBFS.PaperWholeSpacePrepareCore
open History Completion CertificateHeap PaperWholeSpacePrepare

theorem events_nodes (cells : Nat → List Nat) (T : Nat) (shape : Shape Nat) :
    EventCharge.laterEvents T (interpret cells shape)≤(handles shape).length := by
  induction shape with
  | cell _ _ => change 0≤1;omega
  | done _ _ _ => change 0≤1;omega
  | branch i kind time left right hl hr =>
    simp only [interpret,EventCharge.laterEvents,handles,List.length_cons,List.length_append]
    split <;> omega

theorem bound (E : Nat → Nat → Bool) (r pivot : Nat) (V pre post : List Nat) (source : OrderCore.State Nat)
    (model : OrderCore.Model E r V (pre++pivot::post) source)
    (root : r∈V) (unique : V.Nodup) (closed : Closed E V)
    (supported : StoredExecutable.Supported source.machine.base) :
    let cutoff:=(source.globalOrder.position pivot).getD 0
    let input:=(StoredEnumeration.build source.globalOrder source.machine pivot (source.registered+1)).input
    ∀ point,point∈points source.machine.base source.machine.done cutoff supported input →
      point≤65536*(PaperTimeClausesModel.graphSize E V+1) := by
  let kept:=pre++[pivot]
  let input:=(StoredEnumeration.build source.globalOrder source.machine pivot (V.length+1)).input
  obtain ⟨cells,order,shape,base,recorded,doneRep⟩:=model.machine.2
  have enumeration:=StoredEnumeration.build_correct_cost source.globalOrder source.machine pre post pivot
    (run E 1 (pre++pivot::post) (Size.initial r V)) cells order shape (V.length+1)
    model.globalOrder model.machine base recorded
    (StoredEnumeration.recorded_fuel E r V (pre++pivot::post) (interpret cells shape) root recorded)
  have valid : Execution.Valid E r [] 1 (kept++post) (Size.initial r V):=by
    simpa only [kept,List.append_assoc,List.singleton_append] using model.rooted.2.2.2
  have replay : Equiv (interpret cells shape) (run E 1 (kept++post) (Size.initial r V)):=by
    simpa only [kept,List.append_assoc,List.singleton_append] using recorded
  have inputEq : input=post++(fringe (interpret cells shape)).flatten:=enumeration.2.1
  have prefixLength : kept.length=pre.length+1:=by simp only [kept,List.length_append,List.length_singleton]
  have cutMembers:=StoredCutRestore.recorded_members E r V kept post source.machine.base cells order shape
    base root unique valid replay
  rw [StoredCut.cutCells_fringe,←inputEq] at cutMembers
  have cutRemaining:=StoredPrefix.cut_remaining E r V kept post (interpret cells shape)
    root unique (by simp [kept]) valid replay
  have inputLength : input.length=(remaining V kept).length:=
    (congrArg List.length cutMembers).symm.trans cutRemaining.length_eq
  have inputBound : input.length≤V.length:=by
    rw [inputLength]
    exact List.length_filter_le _ _
  have nodeCount:=(CertificateFootprint.allocated_perm source.machine.base.certificate shape base.certificate base.footprint).length_eq
  have eventCount:=events_nodes cells kept.length shape
  have nodeBound:=PaperCertificatePeakBound.model_bound E r V (pre++pivot::post) source model root unique closed
  have vertexBound : V.length≤PaperTimeClausesModel.graphSize E V:=by
    unfold PaperTimeClausesModel.graphSize;omega
  have actual:=PaperWholeSpacePrepareBound.recorded_bound E r V kept post input source.machine.base source.machine.done
    cells order shape base doneRep root unique valid replay inputEq supported
  have cutoff:=GlobalOrder.pivot_position source.globalOrder pre post pivot model.globalOrder
  dsimp only
  simp only [model.registered,cutoff,Option.getD_some]
  intro point member
  have member' : point∈points source.machine.base source.machine.done kept.length supported input:=by
    simpa only [prefixLength] using member
  have checked:=actual point member'
  omega

end DynamicLexBFS.PaperWholeSpacePrepareCore
