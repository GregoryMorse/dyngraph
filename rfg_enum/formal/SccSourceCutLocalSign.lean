module
public import SccSourceOrbitCancellation
public import InvariantSubsetOrbitCounting

@[expose] public section

/-! The source-cut sign is a function of its selected internal graph
and induced permutation alone. Actual internal SCC orbits, not vertices
or physical component counts, supply the exponent. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def sccSourceEquivariantPartition (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) : EquivariantSetPartition permutation :=
  ⟨sccSetoid E, fun _ _ => iso_scc_iff (permutationInvariantGraphIso permutation E invariant)⟩

theorem sccSourceInducedInvariant {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (selected : InvariantPredicate permutation) :
    PermutationInvariant (invariantSubsetPermutation permutation selected) (inducedRelation E selected.val) :=
  fun a b => invariant a.val b.val

def sccSourceRestrictedComponentLabels {permutation : LabelIso V V} {E : V → V → Prop}
    (cut : SccSourceInvariantCut permutation E) :
    LabelIso (Component (inducedRelation E cut.val.val))
      (Quotient (restrictSetPartition (sccSetoid E) cut.val.val)) where
  forward := Quotient.lift (fun v => Quotient.mk (restrictSetPartition (sccSetoid E) cut.val.val) v)
    (fun a b same => Quotient.sound ((scc_source_cut_induced_scc_iff cut.property.2 a b).mp same))
  backward := Quotient.lift (fun v => componentOf (inducedRelation E cut.val.val) v)
    (fun a b same => Quotient.sound ((scc_source_cut_induced_scc_iff cut.property.2 a b).mpr same))
  left_inverse := by
    intro component
    induction component using Quotient.inductionOn with | h _ => rfl
  right_inverse := by
    intro component
    induction component using Quotient.inductionOn with | h _ => rfl

theorem scc_source_restricted_components_commute {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (cut : SccSourceInvariantCut permutation E)
    (component : Component (inducedRelation E cut.val.val)) :
    (sccSourceRestrictedComponentLabels cut).forward
      ((sccSourceComponentPermutation (invariantSubsetPermutation permutation cut.val)
        (inducedRelation E cut.val.val) (sccSourceInducedInvariant invariant cut.val)).forward component) =
    (equivariantPartitionBlockPermutation
      (equivariantPartitionRestriction (sccSourceEquivariantPartition permutation E invariant) cut.val)).forward
        ((sccSourceRestrictedComponentLabels cut).forward component) := by
  induction component using Quotient.inductionOn with | h _ => rfl

noncomputable def sccSourceGraphOrbitCount (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) : Nat :=
  (sccSourceOrbitListing vertices permutation E invariant).elements.length

theorem scc_source_cut_internal_orbit_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E)
    (cut : SccSourceInvariantCut permutation E) :
    selectionSize (sccSourceOrbitListing vertices permutation E invariant).elements
      (sccSourceCutToChoices invariant cut).val =
    sccSourceGraphOrbitCount (subtypeListing vertices cut.val.val) (invariantSubsetPermutation permutation cut.val)
      (inducedRelation E cut.val.val) (sccSourceInducedInvariant invariant cut.val) := by
  let partition := sccSourceEquivariantPartition permutation E invariant
  have saturated : PartitionSaturated partition.val cut.val.val :=
    ((scc_source_cut_union_iff E cut.val.val).mp cut.property).1
  have selectedCount := restricted_partition_selected_orbit_count vertices partition cut.val saturated
  let source := sccSourceOrbitListing (subtypeListing vertices cut.val.val)
    (invariantSubsetPermutation permutation cut.val) (inducedRelation E cut.val.val)
      (sccSourceInducedInvariant invariant cut.val)
  let target := equivariantPartitionBlockOrbitListing (subtypeListing vertices cut.val.val)
    (equivariantPartitionRestriction partition cut.val)
  let labels := equivariantOrbitLabels (sccSourceRestrictedComponentLabels cut)
    (sccSourceComponentPermutation (invariantSubsetPermutation permutation cut.val)
      (inducedRelation E cut.val.val) (sccSourceInducedInvariant invariant cut.val))
    (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition cut.val))
    (scc_source_restricted_components_commute invariant cut)
  have sameCount := bijection_listing_length source target
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact selectedCount.trans sameCount.symm

theorem scc_source_cut_sign_is_internal (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E)
    (cut : SccSourceInvariantCut permutation E) :
    sccSourceCutOrbitSign vertices permutation E invariant cut =
      AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices cut.val.val)
        (invariantSubsetPermutation permutation cut.val) (inducedRelation E cut.val.val)
          (sccSourceInducedInvariant invariant cut.val)) :=
  congrArg AlternatingSign (scc_source_cut_internal_orbit_count vertices permutation E invariant cut)

theorem scc_source_cut_whole_internal_sign_cancellation (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (nonempty : Nonempty V) :
    ((sccSourceInvariantCutListing vertices permutation E).elements.map (fun cut =>
      AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices cut.val.val)
        (invariantSubsetPermutation permutation cut.val) (inducedRelation E cut.val.val)
          (sccSourceInducedInvariant invariant cut.val)))).sum = 0 := by
  have same := congrArg List.sum (List.map_congr_left
    (l := (sccSourceInvariantCutListing vertices permutation E).elements)
    (fun cut _ => scc_source_cut_sign_is_internal vertices permutation E invariant cut))
  exact same.symm.trans (scc_source_cut_nonempty_cancellation vertices permutation E invariant nonempty)

theorem scc_source_cut_whole_internal_sign_unit (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) :
    ((sccSourceInvariantCutListing vertices permutation E).elements.map (fun cut =>
      AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices cut.val.val)
        (invariantSubsetPermutation permutation cut.val) (inducedRelation E cut.val.val)
          (sccSourceInducedInvariant invariant cut.val)))).sum =
      if vertices.elements.length = 0 then 1 else 0 := by
  have same := congrArg List.sum (List.map_congr_left
    (l := (sccSourceInvariantCutListing vertices permutation E).elements)
    (fun cut _ => scc_source_cut_sign_is_internal vertices permutation E invariant cut))
  exact same.symm.trans (scc_source_cut_whole_unit vertices permutation E invariant)

end ReducibleFlow.Formal

