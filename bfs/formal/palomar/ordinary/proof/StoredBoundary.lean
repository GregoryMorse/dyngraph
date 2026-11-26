module
public import CutPending

@[expose] public section

/-! Stored cut discovery, node/index clearing, actual partition draining,
computed boundary correction, ordered row splicing and named seeding form
one executable boundary builder. No corrected joint state is supplied. -/
namespace DynamicLexBFS.StoredBoundary
open History CertificateHeap
variable {α : Type} [DecidableEq α]

def correct (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (shape : Shape α) (T : Nat) (hv : CertificateRecord.Valid state.certificate shape)
    (he : CertificateFootprint.Exact state.certificate shape) (input : List α)
    (ins : Bool) (pivot y : α) : CutPartition.Output α :=
  let prepared := CutPending.prepare state done shape T hv he input
  let rebuilt := BoundarySeed.rebuild prepared.view prepared.partition prepared.rows ins pivot y T
  ⟨rebuilt.state,rebuilt.done,prepared.charge+rebuilt.charge+3⟩

theorem correct_cost (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre suffix input : List α) (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre ++ pivot :: suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (run E 1 (pre ++ pivot :: suffix) (Size.initial r V)))
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten)
    (hy : y ∈ (fringe (cut (pre.length+1) (interpret cells shape))).flatten) (ha : E pivot y = !ins) :
    let out := correct state done shape (pre.length+1) hm.certificate hm.footprint input ins pivot y
    (∃ newCells newShape newOrder, CertificateMachine.Model out.state newCells newOrder newShape ∧
      CertificateLeafMap.Rep out.done newShape ∧
      interpret newCells newShape = Dynamic.amend ins pivot y (pre.length+1)
        (cut (pre.length+1) (interpret cells shape)) ∧
      newOrder.map newCells = fringe (interpret newCells newShape)) ∧
    out.charge ≤ 90*input.length+16*EventCharge.laterEvents (pre.length+1) (interpret cells shape)+93 := by
  have hv' : Execution.Valid E r [] 1 ((pre ++ [pivot]) ++ suffix) (Size.initial r V) := by
    simpa only [List.append_assoc,List.singleton_append] using hv
  have he' : Equiv (interpret cells shape) (run E 1 ((pre ++ [pivot]) ++ suffix) (Size.initial r V)) := by
    simpa only [List.append_assoc,List.singleton_append] using he
  obtain ⟨cutCells,cutShape,hp⟩ := CutPending.prepare_correct_cost E r V (pre ++ [pivot]) suffix input
    state done cells order shape hm hd hr hn hv' he' hi
  simp only [List.length_append,List.length_singleton] at hp
  have hz : ∀ c ∈ (CutContext.liveCells cutCells cutShape).map Prod.fst, 0 < c := by
    rw [← hp.rows]
    exact hp.positive
  have hb := BoundarySeed.recorded_rebuild_correct_cost _ _ cutCells cutShape ins E r pivot y V pre suffix
    (interpret cells shape) hp.model hp.drained he hp.history hy ha hz
  rw [← hp.rows] at hb
  refine ⟨?_,?_⟩
  · obtain ⟨newCells,newShape,newOrder,hmodel,hdone,hh,horder⟩ := hb.1
    exact ⟨newCells,newShape,newOrder,hmodel,hdone,hh,horder⟩
  · have hmass := congrArg List.length hp.members
    rw [hp.rows,CutContext.live_cells_fringe,hp.history] at hmass
    have hcut := hp.charge
    have hrepair := hb.2
    simp only [correct]
    omega

end DynamicLexBFS.StoredBoundary
