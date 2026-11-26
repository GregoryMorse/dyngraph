module
public import CutReuse

@[expose] public section

/-! Stored fringe discovery, actual old-partition draining, cut restoration
and seeding execute in sequence. Seeding reuses the drained indexed stores;
there is no replacement of those stores by fresh logical maps. -/
namespace DynamicLexBFS.StoredCutReuse
open History CertificateHeap
variable {α : Type} [DecidableEq α]

def restore (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (shape : Shape α) (T : Nat) (hv : CertificateRecord.Valid state.certificate shape)
    (he : CertificateFootprint.Exact state.certificate shape) (input : List α) : CutPartition.Output α :=
  let found := StoredFringeProgram.reconstruct state done shape T hv he input
  let rebuilt := CutReuse.rebuild state done input found.cells
  ⟨rebuilt.state,rebuilt.done,found.charge+rebuilt.charge+2⟩

theorem stored_projection (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (shape : Shape α) (T : Nat) (hv : CertificateRecord.Valid state.certificate shape)
    (he : CertificateFootprint.Exact state.certificate shape) (input : List α) :
    let reused := restore state done shape T hv he input
    let fresh := StoredCutRestore.restore state done shape T hv he input
    reused.state.certificate = fresh.state.certificate ∧
      reused.state.cellNode = fresh.state.cellNode ∧ reused.state.nextSlot = fresh.state.nextSlot ∧
      reused.done = fresh.done :=
  CutReuse.stored_projection state done input _

theorem restore_correct_cost (E : α → α → Bool) (r : α)
    (V pre suffix input : List α) (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre ++ suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (run E 1 (pre ++ suffix) (Size.initial r V)))
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten) :
    let out := restore state done shape pre.length hm.certificate hm.footprint input
    (∃ newCells newShape newOrder, CertificateMachine.Model out.state newCells newOrder newShape ∧
      CertificateLeafMap.Rep out.done newShape ∧
      interpret newCells newShape = cut pre.length (interpret cells shape) ∧
      newOrder.map newCells = fringe (cut pre.length (interpret cells shape))) ∧
    out.charge ≤ 69 * input.length + 16 * EventCharge.laterEvents pre.length (interpret cells shape) + 8 := by
  have found := StoredFringeProgram.recorded_correct_cost E r V pre suffix input state done cells order shape
    hm hd hr hn hv he hi
  have ht : Fringe.Chronological 0 (interpret cells shape) :=
    (Fringe.chronological_equiv _ _ he 0).mpr (Fringe.recorded_chronological E r V (pre ++ suffix))
  have hs := RecordedSupport.recorded_supported E r V (pre ++ suffix) (interpret cells shape) he
  have rebuilt := CutReuse.rebuild_linear state done cells order shape pre.length 0 suffix input hm hd hs ht hi
  refine ⟨?_,?_⟩
  · obtain ⟨newCells,newShape,newOrder,hmodel,hdone,hh,horder⟩ := rebuilt.1
    refine ⟨newCells,newShape,newOrder,?_,?_,hh,?_⟩
    · simpa only [restore,found.1] using hmodel
    · simpa only [restore,found.1] using hdone
    · rw [StoredCut.cutCells_fringe] at horder
      exact horder
  · have hmembers := StoredCutRestore.recorded_members E r V pre suffix state cells order shape hm hr hn hv he
    rw [← hi] at hmembers
    have hmass := congrArg List.length hmembers
    have hc := rebuilt.2
    rw [hmass] at hc
    have hf := found.2.2
    simp only [restore,found.1]
    omega

end DynamicLexBFS.StoredCutReuse
