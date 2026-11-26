module
public import SelfcoreLiteralNativeReverseChildTaggedIso

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

section
variable (firstLevel secondLevel : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
  (first : selfcoreLiteralNativeChainChoice firstLevel remaining firstState)
  (second : selfcoreLiteralNativeChainChoice secondLevel remaining secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
    (selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second))

theorem selfcore_literal_cross_frame_ALL_original_child_minimum_tags
    (a : {a : firstState.carrier // firstState.returned.graph.val (some a) none})
    (b : {b : secondState.carrier // secondState.returned.graph.val (some b) none})
    (points : iso.graph.forward (some (selfcoreLiteralNativeChainOldEmbedding firstLevel remaining firstState first a.val))=
      some (selfcoreLiteralNativeChainOldEmbedding secondLevel remaining secondState second b.val)) :
    firstState.assignment a=secondState.assignment b := by
  let fn := selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first
  let sn := selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second
  let fe := selfcoreLiteralNativeChainOldEmbedding firstLevel remaining firstState first
  let se := selfcoreLiteralNativeChainOldEmbedding secondLevel remaining secondState second
  have shots := iso.graph.edge_iff (some (fe a.val)) none
  rw [points,iso.fresh] at shots
  have fp := selfcore_literal_M_actual_source_tag_return_peeling_and_settled_exit firstLevel remaining firstState first a
  have sp := selfcore_literal_M_actual_source_tag_return_peeling_and_settled_exit secondLevel remaining secondState second b
  by_cases shot : fn.returned.graph.val (some (fe a.val)) none
  · have other : sn.returned.graph.val (some (se b.val)) none := shots.mp shot
    have retainedFirst := fp.1.mp shot
    have retainedSecond := sp.1.mp other
    let fr : {v : fn.carrier // fn.returned.graph.val (some v) none} := ⟨fe a.val,shot⟩
    let sr : {v : sn.carrier // sn.returned.graph.val (some v) none} := ⟨se b.val,other⟩
    have moved := selfcore_return_iso_shooter_ALL_forward_physical_coordinates iso.graph iso.fresh fr
    have rowSame : (selfcoreReturnIsoShooterLabels iso.graph iso.fresh).forward fr=sr :=
      Subtype.ext (Option.some.inj (points.symm.trans moved)).symm
    have minimum := iso.minimum fr
    rw [rowSame] at minimum
    have ft := selfcore_literal_M_retained_ORIGINAL_physical_shooter_tag_value_exact firstLevel remaining firstState first ⟨a,retainedFirst⟩
    have st := selfcore_literal_M_retained_ORIGINAL_physical_shooter_tag_value_exact secondLevel remaining secondState second ⟨b,retainedSecond⟩
    apply Fin.ext
    exact ft.symm.trans ((congrArg Fin.val minimum.symm).trans st)
  · have absent : ¬ sn.returned.graph.val (some (se b.val)) none := fun edge => shot (shots.mpr edge)
    apply Fin.ext
    exact (fp.2.1.mpr shot).trans (sp.2.1.mpr absent).symm

theorem selfcore_literal_cross_frame_ALL_actual_current_minimum_tags
    (a : Fin (selfcoreLiteralMLevelKey firstLevel).1)
    (b : Fin (selfcoreLiteralMLevelKey secondLevel).1)
    (points : iso.graph.forward
      (some ((selfcoreLiteralMNextTaggedShooterLabels firstLevel remaining firstState first).forward (.inl a)).val)=
      some ((selfcoreLiteralMNextTaggedShooterLabels secondLevel remaining secondState second).forward (.inl b)).val) :
    first.fst a=second.fst b := by
  let fr := (selfcoreLiteralMNextTaggedShooterLabels firstLevel remaining firstState first).forward (.inl a)
  let sr := (selfcoreLiteralMNextTaggedShooterLabels secondLevel remaining secondState second).forward (.inl b)
  have moved := selfcore_return_iso_shooter_ALL_forward_physical_coordinates iso.graph iso.fresh fr
  have rowSame : (selfcoreReturnIsoShooterLabels iso.graph iso.fresh).forward fr=sr :=
    Subtype.ext (Option.some.inj (points.symm.trans moved)).symm
  have minimum := iso.minimum fr
  rw [rowSame] at minimum
  have firstTag := selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments firstLevel remaining firstState first (.inl a)
  have secondTag := selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments secondLevel remaining secondState second (.inl b)
  exact firstTag.symm.trans (minimum.symm.trans secondTag)

variable (childGraph : GraphIso firstState.returned.graph.val secondState.returned.graph.val)
  (childFresh : childGraph.forward none=none)
  (childRoot : childGraph.forward (some firstState.point)=some secondState.point)
  (childMark : childGraph.forward (some firstState.mark)=some secondState.mark)
  (bodyPoints : ∀ a : firstState.carrier,iso.graph.forward
    (some (selfcoreLiteralNativeChainOldEmbedding firstLevel remaining firstState first a))=
    some (selfcoreLiteralNativeChainOldEmbedding secondLevel remaining secondState second
      ((selfcoreReturnIsoWholeBodyLabels childGraph childFresh).forward a)))

include bodyPoints in
theorem selfcore_literal_cross_frame_recovered_child_ALL_minimum_assignments
    (a : {a : firstState.carrier // firstState.returned.graph.val (some a) none}) :
    secondState.assignment ((selfcoreReturnIsoShooterLabels childGraph childFresh).forward a)=firstState.assignment a := by
  let b := (selfcoreReturnIsoShooterLabels childGraph childFresh).forward a
  have physical := selfcore_return_iso_WHOLE_body_ALL_shooter_coordinates childGraph childFresh a
  have points := bodyPoints a.val
  rw [← physical] at points
  exact (selfcore_literal_cross_frame_ALL_original_child_minimum_tags firstLevel secondLevel remaining firstState secondState first second iso a b points).symm

include childRoot childMark bodyPoints in
noncomputable def selfcoreLiteralCrossFrameRecoveredChildTaggedIso : SelfcoreNativeChainStateIso firstState secondState :=
  ⟨childGraph,childFresh,childRoot,childMark,
    selfcore_literal_cross_frame_recovered_child_ALL_minimum_assignments firstLevel secondLevel remaining firstState secondState first second iso childGraph childFresh bodyPoints⟩

end
end ReducibleFlow.Formal

