module
public import CutPartition

@[expose] public section

/-! Stored leaf lookup and memoized fringe discovery feed the actual node
collapses and indexed-list seeding. The output is a joint representation of
the exact cut history; no output partition or collapsed heap is an input. -/
namespace DynamicLexBFS.StoredCutRestore
open History CertificateHeap
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem encoded_values (groups : List (Nat × List α)) :
    (FringeExact.encode groups).map Prod.fst = (groups.map Prod.snd).flatten := by
  induction groups with
  | nil => rfl
  | cons row rest ih =>
    change (row.2.map (fun v => (v,row.1)) ++ FringeExact.encode rest).map Prod.fst =
      row.2 ++ (rest.map Prod.snd).flatten
    rw [List.map_append,List.map_map,ih]
    change row.2.map id ++ (rest.map Prod.snd).flatten = _
    rw [List.map_id]

omit [DecidableEq α] in
theorem cut_members (state : CertificateRecord.State α) (cells : Nat → List α)
    (shape : Shape α) (T : Nat) (hv : CertificateRecord.Valid state shape)
    (he : CertificateFootprint.Exact state shape) (hc : Fringe.Chronological 0 (interpret cells shape)) :
    ((StoredCut.cutCells cells T shape).map Prod.snd).flatten =
      (StoredCut.liveLeaves cells T shape).map Prod.fst := by
  rw [← encoded_values,StoredCut.cutCells_labels,← StoredCut.stored_cut_targets state shape cells T hv he hc]
  simp only [List.map_map,Function.comp_def]

theorem recorded_members (E : α → α → Bool) (r : α) (V pre suffix : List α)
    (state : CertificateMachine.State α) (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : CertificateMachine.Model state cells order shape) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre ++ suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (run E 1 (pre ++ suffix) (Size.initial r V))) :
    ((StoredCut.cutCells cells pre.length shape).map Prod.snd).flatten =
      suffix ++ (fringe (interpret cells shape)).flatten := by
  have ht : Fringe.Chronological 0 (interpret cells shape) :=
    (Fringe.chronological_equiv _ _ he 0).mpr (Fringe.recorded_chronological E r V (pre ++ suffix))
  rw [cut_members state.certificate cells shape pre.length hm.certificate hm.footprint ht,
    StoredFringeInput.recorded_live_order E r V pre suffix cells shape hr hn hv he]

def restore (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (shape : Shape α) (T : Nat) (hv : CertificateRecord.Valid state.certificate shape)
    (he : CertificateFootprint.Exact state.certificate shape) (input : List α) : CutPartition.Output α :=
  let found := StoredFringeProgram.reconstruct state done shape T hv he input
  let rebuilt := CutPartition.rebuild (CollapseView.ofMachine state done) found.cells
  ⟨rebuilt.state,rebuilt.done,found.charge+rebuilt.charge+2⟩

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
    out.charge ≤ 51 * input.length + 16 * EventCharge.laterEvents pre.length (interpret cells shape) + 6 := by
  have found := StoredFringeProgram.recorded_correct_cost E r V pre suffix input state done cells order shape
    hm hd hr hn hv he hi
  have ht : Fringe.Chronological 0 (interpret cells shape) :=
    (Fringe.chronological_equiv _ _ he 0).mpr (Fringe.recorded_chronological E r V (pre ++ suffix))
  have hs := RecordedSupport.recorded_supported E r V (pre ++ suffix) (interpret cells shape) he
  have rebuilt := CutPartition.rebuild_linear (CollapseView.ofMachine state done) cells shape pre.length 0
    (CollapseView.of_machine_model state done cells order shape hm hd) hs ht
  refine ⟨?_,?_⟩
  · obtain ⟨newCells,newShape,newOrder,hmodel,hdone,hh,horder⟩ := rebuilt.1
    refine ⟨newCells,newShape,newOrder,?_,?_,hh,?_⟩
    · simpa only [restore,found.1] using hmodel
    · simpa only [restore,found.1] using hdone
    · rw [StoredCut.cutCells_fringe] at horder
      exact horder
  · have hmembers := recorded_members E r V pre suffix state cells order shape hm hr hn hv he
    rw [← hi] at hmembers
    have hmass := congrArg List.length hmembers
    have hc := rebuilt.2
    rw [hmass] at hc
    have hf := found.2.2
    simp only [restore,found.1]
    omega

end DynamicLexBFS.StoredCutRestore
