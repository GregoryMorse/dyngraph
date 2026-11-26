module
public import EndpointUnmarkedFrames
public import SumCounting

@[expose] public section

/-! BOTH whole maps for the FOUR physical endpoint placements. Region fixed
vertices are explicitly equivalent to fixed vertices of the induced permutation;
the isolated-isolated branch retains the actual DISTINCT ordered pair. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EndpointRegionFixedPoint (permutation : LabelIso V V) (selected : InvariantPredicate permutation) :=
  {point : PermutationFixedPoint permutation // selected.val point.val}

def endpointRegionFixedPointLabels (permutation : LabelIso V V) (selected : InvariantPredicate permutation) :
    LabelIso (EndpointRegionFixedPoint permutation selected) (PermutationFixedPoint (invariantSubsetPermutation permutation selected)) where
  forward point := ⟨⟨point.val.val, point.property⟩, Subtype.ext point.val.property⟩
  backward point := ⟨⟨point.val.val, congrArg Subtype.val point.property⟩, point.val.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def endpointRegionFixedPointListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) : FiniteListing (EndpointRegionFixedPoint permutation selected) :=
  subtypeListing (permutationFixedPointListing vertices permutation) (fun point => selected.val point.val)

abbrev EndpointPlacementData {permutation : LabelIso V V} (frame : EndpointUnmarkedFrame permutation) :=
  Sum (EndpointRegionFixedPoint permutation frame.sourceOnly × EndpointRegionFixedPoint permutation frame.sinkOnly)
    (Sum (EndpointRegionFixedPoint permutation frame.sourceOnly × EndpointRegionFixedPoint permutation frame.isolated)
      (Sum (EndpointRegionFixedPoint permutation frame.isolated × EndpointRegionFixedPoint permutation frame.sinkOnly)
        (DistinctPermutationFixedPair (invariantSubsetPermutation permutation frame.isolated))))

def endpointDisjointRegionPair {permutation : LabelIso V V} {firstRegion secondRegion : InvariantPredicate permutation}
    (disjoint : ∀ v, firstRegion.val v → ¬ secondRegion.val v)
    (first : EndpointRegionFixedPoint permutation firstRegion) (second : EndpointRegionFixedPoint permutation secondRegion) :
    DistinctPermutationFixedPair permutation :=
  ⟨first.val, ⟨second.val, fun same => disjoint first.val.val first.property
    (by simpa only [same] using second.property)⟩⟩

def endpointMarksMerge {permutation : LabelIso V V} {frame : EndpointUnmarkedFrame permutation} :
    EndpointPlacementData frame → EndpointRegionMarks frame
  | .inl data => ⟨endpointDisjointRegionPair frame.sourceSinkDisjoint data.fst data.snd,
      Or.inl data.fst.property, Or.inl data.snd.property⟩
  | .inr (.inl data) => ⟨endpointDisjointRegionPair frame.sourceIsolatedDisjoint data.fst data.snd,
      Or.inl data.fst.property, Or.inr data.snd.property⟩
  | .inr (.inr (.inl data)) => ⟨endpointDisjointRegionPair
      (fun v isolated sink => frame.sinkIsolatedDisjoint v sink isolated) data.fst data.snd,
      Or.inr data.fst.property, Or.inl data.snd.property⟩
  | .inr (.inr (.inr data)) =>
      let labels := endpointRegionFixedPointLabels permutation frame.isolated
      ⟨⟨(labels.backward data.fst).val,
        ⟨(labels.backward data.snd.val).val, fun same => data.snd.property
          (congrArg labels.forward (Subtype.ext same))⟩⟩,
        Or.inr (labels.backward data.fst).property, Or.inr (labels.backward data.snd.val).property⟩

noncomputable def endpointMarksSplit {permutation : LabelIso V V} {frame : EndpointUnmarkedFrame permutation}
    (marks : EndpointRegionMarks frame) : EndpointPlacementData frame := by
  classical
  exact if firstSource : frame.sourceOnly.val marks.val.fst.val then
    if secondSink : frame.sinkOnly.val marks.val.snd.val.val then
      .inl (⟨marks.val.fst, firstSource⟩, ⟨marks.val.snd.val, secondSink⟩)
    else .inr (.inl (⟨marks.val.fst, firstSource⟩, ⟨marks.val.snd.val, marks.property.2.resolve_left secondSink⟩))
  else if secondSink : frame.sinkOnly.val marks.val.snd.val.val then
    .inr (.inr (.inl (⟨marks.val.fst, marks.property.1.resolve_left firstSource⟩, ⟨marks.val.snd.val, secondSink⟩)))
  else
    let labels := endpointRegionFixedPointLabels permutation frame.isolated
    .inr (.inr (.inr ⟨labels.forward ⟨marks.val.fst, marks.property.1.resolve_left firstSource⟩,
      ⟨labels.forward ⟨marks.val.snd.val, marks.property.2.resolve_left secondSink⟩,
        fun same => marks.val.snd.property (congrArg (fun point => (labels.backward point).val) same)⟩⟩))

theorem endpoint_marks_merge_split {permutation : LabelIso V V} {frame : EndpointUnmarkedFrame permutation}
    (marks : EndpointRegionMarks frame) : endpointMarksMerge (endpointMarksSplit marks) = marks := by
  classical
  unfold endpointMarksSplit
  split
  · split <;> apply Subtype.ext <;> rfl
  · split <;> apply Subtype.ext <;> rfl

theorem endpoint_marks_split_merge {permutation : LabelIso V V} {frame : EndpointUnmarkedFrame permutation}
    (data : EndpointPlacementData frame) : endpointMarksSplit (endpointMarksMerge data) = data := by
  classical
  cases data with
  | inl data =>
    refine Eq.trans (dite_eq_left data.fst.property) ?_
    exact Eq.trans (dite_eq_left data.snd.property) rfl
  | inr data =>
    cases data with
    | inl data =>
      have notSink := fun member => frame.sinkIsolatedDisjoint data.snd.val.val member data.snd.property
      refine Eq.trans (dite_eq_left data.fst.property) ?_
      exact Eq.trans (dite_eq_right notSink) rfl
    | inr data =>
      cases data with
      | inl data =>
        have notSource := fun member => frame.sourceIsolatedDisjoint data.fst.val.val member data.fst.property
        refine Eq.trans (dite_eq_right notSource) ?_
        exact Eq.trans (dite_eq_left data.snd.property) rfl
      | inr data =>
        have notSource : ¬ frame.sourceOnly.val data.fst.val.val :=
          fun member => frame.sourceIsolatedDisjoint _ member data.fst.val.property
        have notSink : ¬ frame.sinkOnly.val data.snd.val.val.val :=
          fun member => frame.sinkIsolatedDisjoint _ member data.snd.val.val.property
        refine Eq.trans (dite_eq_right notSource) ?_
        exact Eq.trans (dite_eq_right notSink) rfl

noncomputable def endpointPlacementLabels (permutation : LabelIso V V) (frame : EndpointUnmarkedFrame permutation) :
    LabelIso (EndpointRegionMarks frame) (EndpointPlacementData frame) where
  forward := endpointMarksSplit
  backward := endpointMarksMerge
  left_inverse := endpoint_marks_merge_split
  right_inverse := endpoint_marks_split_merge

noncomputable def endpointPlacementDataListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) : FiniteListing (EndpointPlacementData frame) :=
  sumListing (productListing (endpointRegionFixedPointListing vertices permutation frame.sourceOnly)
    (endpointRegionFixedPointListing vertices permutation frame.sinkOnly))
    (sumListing (productListing (endpointRegionFixedPointListing vertices permutation frame.sourceOnly)
      (endpointRegionFixedPointListing vertices permutation frame.isolated))
      (sumListing (productListing (endpointRegionFixedPointListing vertices permutation frame.isolated)
        (endpointRegionFixedPointListing vertices permutation frame.sinkOnly))
        (distinctPermutationFixedPairListing (subtypeListing vertices frame.isolated.val)
          (invariantSubsetPermutation permutation frame.isolated))))

end ReducibleFlow.Formal

