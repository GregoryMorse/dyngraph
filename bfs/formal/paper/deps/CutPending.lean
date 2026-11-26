module
public import BoundarySeed

@[expose] public section

/-! Expose the computed cut view, its held rows and the drained old linked
stores before seeding. The boundary edit can consume these directly, avoiding
a discarded intermediate partition construction. -/
namespace DynamicLexBFS.CutPending
open History CertificateHeap
variable {α : Type} [DecidableEq α]

structure Output (α : Type) where
  view : CollapseView.State α
  partition : IndexedRefinement.State α
  rows : List (Nat × List α)
  charge : Nat

def prepare (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (shape : Shape α) (T : Nat) (hv : CertificateRecord.Valid state.certificate shape)
    (he : CertificateFootprint.Exact state.certificate shape) (input : List α) : Output α :=
  let found := StoredFringeProgram.reconstruct state done shape T hv he input
  let drained := IndexedDrain.drain input state.partition
  let collected := CutCollect.execute found.cells (CollapseView.ofMachine state done)
  ⟨collected.state,drained.1,collected.rows,found.charge+drained.2+collected.charge+4⟩

structure Result (old : Tree α) (T : Nat) (input : List α) (out : Output α)
    (cells : Nat → List α) (shape : Shape α) : Prop where
  model : CollapseView.Model out.view cells shape
  drained : IndexedRefinement.Valid out.partition (fun _ => []) []
  rows : out.rows = CutContext.liveCells cells shape
  history : interpret cells shape = cut T old
  positive : ∀ c ∈ out.rows.map Prod.fst, 0 < c
  members : (out.rows.map Prod.snd).flatten = input
  charge : out.charge ≤ 56*input.length+16*EventCharge.laterEvents T old+6

theorem prepare_correct_cost (E : α → α → Bool) (r : α) (V pre suffix input : List α)
    (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre ++ suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (run E 1 (pre ++ suffix) (Size.initial r V)))
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten) :
    ∃ newCells newShape, Result (interpret cells shape) pre.length input
      (prepare state done shape pre.length hm.certificate hm.footprint input) newCells newShape := by
  let groups := StoredCut.cutCells cells pre.length shape
  let view := CollapseView.ofMachine state done
  have found := StoredFringeProgram.recorded_correct_cost E r V pre suffix input state done cells order shape
    hm hd hr hn hv he hi
  have ht : Fringe.Chronological 0 (interpret cells shape) :=
    (Fringe.chronological_equiv _ _ he 0).mpr (Fringe.recorded_chronological E r V (pre ++ suffix))
  have hs := RecordedSupport.recorded_supported E r V (pre ++ suffix) (interpret cells shape) he
  have hview := CollapseView.of_machine_model state done cells order shape hm hd
  have hdrain := IndexedDrainBound.drain_input state cells order shape suffix input hm hi
  obtain ⟨newCells,newShape,hcut⟩ := CutRebuild.execute_correct view cells .hole shape pre.length hview hs
  have hmembers := StoredCutRestore.recorded_members E r V pre suffix state cells order shape hm hr hn hv he
  rw [← hi] at hmembers
  refine ⟨newCells,newShape,⟨?_,?_,?_,hcut.history,?_,?_,?_⟩⟩
  · simpa only [prepare,found.1,CutCollect.state_eq,view,CertificateContext.plug] using hcut.model
  · simpa only [prepare] using hdrain.1
  · simp only [prepare,found.1,CutCollect.rows_eq]
    exact hcut.live.symm
  · simpa only [prepare,found.1] using CutCollect.rows_positive groups view hm.positive
  · simpa only [prepare,found.1,CutCollect.rows_values] using hmembers
  · have hne : ∀ C ∈ groups.map Prod.snd, C ≠ [] := by
      rw [StoredCut.cutCells_fringe]
      exact Completion.fringe_cells_nonempty _
    have hcount := IndexedSeed.group_count_le_mass (groups.map Prod.snd) hne
    simp only [List.length_map] at hcount
    have hmass : (groups.map Prod.snd).flatten.length = input.length := congrArg List.length hmembers
    rw [hmass] at hcount
    have hnodes := StoredCutForest.roots_mass cells pre.length 0 shape ht
    have hlen := congrArg List.length (StoredCutForest.roots_cells cells pre.length shape)
    simp only [List.length_map] at hlen
    rw [hlen] at hnodes
    have hc := hcut.charge
    change (CutLoop.execute groups view).2 ≤
      4*StoredCutForest.nodeMass (StoredCutForest.roots cells pre.length shape)+8*groups.length at hc
    have hf := found.2.2
    have hd' := hdrain.2
    simp only [prepare,found.1,CutCollect.charge_eq]
    change (StoredFringeProgram.reconstruct state done shape pre.length hm.certificate hm.footprint input).charge +
      (IndexedDrain.drain input state.partition).2 + ((CutLoop.execute groups view).2+5*groups.length)+4 ≤ _
    change StoredCutForest.nodeMass (StoredCutForest.roots cells pre.length shape) ≤
      groups.length+2*EventCharge.laterEvents pre.length (interpret cells shape) at hnodes
    omega

end DynamicLexBFS.CutPending
