module
public import SelfcoreLiteralNativeStepChoiceRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_literal_native_M_step_tagged_physical_iso_recovers_entire_choice
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (first second : selfcoreLiteralNativeChainChoice level remaining state)
    (iso : SelfcoreNativeChainStateIso
      (selfcoreLiteralNativeChainAdvance level remaining state first)
      (selfcoreLiteralNativeChainAdvance level remaining state second))
    (physical : ∀ a : Option (SelfcoreLiteralNativeStepBody level state),iso.graph.forward a=a) :
    first=second := by
  apply selfcore_literal_native_step_actual_signature_injective level remaining state first second
  apply Prod.ext
  · funext a b
    apply propext
    have cells := iso.graph.edge_iff a b
    rw [physical a,physical b] at cells
    exact cells
  · funext source
    let firstRow := (selfcoreLiteralMNextTaggedShooterLabels level remaining state first).forward (.inl source)
    let secondRow := (selfcoreLiteralMNextTaggedShooterLabels level remaining state second).forward (.inl source)
    have actual : firstRow.val=secondRow.val := by
      apply Subtype.ext
      rfl
    have moved := selfcore_return_iso_shooter_ALL_forward_physical_coordinates iso.graph iso.fresh firstRow
    have coordinates := (physical (some firstRow.val)).symm.trans moved
    have rowSame : (selfcoreReturnIsoShooterLabels iso.graph iso.fresh).forward firstRow=secondRow :=
      Subtype.ext ((Option.some.inj coordinates).symm.trans actual)
    have minimum := iso.minimum firstRow
    rw [rowSame] at minimum
    exact minimum.symm

noncomputable def selfcoreLiteralNativeStepRecoveredChildTag
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (source : {a : state.carrier // state.returned.graph.val (some a) none}) : Fin (remaining.length+2) :=
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  if shot : next.returned.graph.val (some (embed source.val)) none then
    (next.assignment ⟨embed source.val,shot⟩).castSucc
  else ⟨remaining.length+1,by omega⟩

theorem selfcore_literal_native_M_step_ALL_child_minimum_tags_recovered_from_actual_next_graph
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (source : {a : state.carrier // state.returned.graph.val (some a) none}) :
    selfcoreLiteralNativeStepRecoveredChildTag level remaining state choice source=state.assignment source := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  have physical := selfcore_literal_M_actual_source_tag_return_peeling_and_settled_exit level remaining state choice source
  by_cases shot : next.returned.graph.val (some (embed source.val)) none
  · have retained : (state.assignment source).val<remaining.length+1 := physical.1.mp shot
    dsimp only [next,embed] at shot
    apply Fin.ext
    simp only [selfcoreLiteralNativeStepRecoveredChildTag,dite_eq_left shot,Fin.val_castSucc]
    exact selfcore_literal_M_retained_ORIGINAL_physical_shooter_tag_value_exact level remaining state choice ⟨source,retained⟩
  · dsimp only [next,embed] at shot
    apply Fin.ext
    simp only [selfcoreLiteralNativeStepRecoveredChildTag,dite_eq_right shot]
    exact (physical.2.1.mpr shot).symm

end ReducibleFlow.Formal


