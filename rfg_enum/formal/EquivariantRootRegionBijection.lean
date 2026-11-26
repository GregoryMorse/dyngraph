module
public import FixedHeaderRegionConfigurations
public import RootRegionBijection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem erase_incoming_permutation_invariant (permutation : LabelIso V V) (header : V)
    (fixed : permutation.forward header = header) {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) :
    PermutationInvariant permutation (eraseIncoming E header) := by
  intro a b
  change (b ≠ header ∧ E a b) ↔
    (permutation.forward b ≠ header ∧ E (permutation.forward a) (permutation.forward b))
  exact ⟨fun edge => ⟨((fixedRootComplementPredicate permutation header fixed).property b).mp edge.1,
    (invariant a b).mp edge.2⟩,
    fun edge => ⟨((fixedRootComplementPredicate permutation header fixed).property b).mpr edge.1,
      (invariant a b).mpr edge.2⟩⟩

theorem root_return_bits_permutation_invariant (permutation : LabelIso V V) (header : V)
    (fixed : permutation.forward header = header) {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) :
    ∀ vertex : RootComplement header, E vertex.val header ↔
      E ((fixedRootComplementPermutation permutation header fixed).forward vertex).val header := by
  intro vertex
  have preserved := invariant vertex.val header
  rw [fixed] at preserved
  exact preserved

theorem root_return_relation_permutation_invariant (permutation : LabelIso V V) (header : V)
    (fixed : permutation.forward header = header) {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (bits : RootComplement header → Prop)
    (bitInvariant : ∀ vertex, bits vertex ↔ bits ((fixedRootComplementPermutation permutation header fixed).forward vertex)) :
    PermutationInvariant permutation (rootReturnRelation E header bits) := by
  intro a b
  constructor
  · rintro (edge | ⟨proper, head, selected⟩)
    · exact Or.inl ((invariant a b).mp edge)
    · have nextProper : permutation.forward a ≠ header :=
        ((fixedRootComplementPredicate permutation header fixed).property a).mp proper
      exact Or.inr ⟨nextProper, (congrArg permutation.forward head).trans fixed,
        (bitInvariant ⟨a, proper⟩).mp selected⟩
  · rintro (edge | ⟨proper, head, selected⟩)
    · exact Or.inl ((invariant a b).mpr edge)
    · have oldProper : a ≠ header :=
        ((fixedRootComplementPredicate permutation header fixed).property a).mpr proper
      have oldHead : b = header := label_iso_injective permutation (head.trans fixed.symm)
      exact Or.inr ⟨oldProper, oldHead, (bitInvariant ⟨a, oldProper⟩).mpr selected⟩

def EquivariantRootRegionData (permutation : LabelIso V V) (header : V)
    (fixed : permutation.forward header = header) :=
  {data : RootRegionData V header // PermutationInvariant permutation data.val.fst.val ∧
    ∀ vertex : RootComplement header, data.val.snd vertex ↔
      data.val.snd ((fixedRootComplementPermutation permutation header fixed).forward vertex)}

noncomputable def equivariantRootRegionDataListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header) :
    FiniteListing (EquivariantRootRegionData permutation header fixed) :=
  subtypeListing (rootRegionDataListing vertices header) _

def equivariantRegionToRootReturnData (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header)
    (graph : EquivariantStrongRootedGraph permutation header) : EquivariantRootRegionData permutation header fixed :=
  ⟨regionToRootReturnData vertices graph.val,
    erase_incoming_permutation_invariant permutation header fixed graph.property,
    root_return_bits_permutation_invariant permutation header fixed graph.property⟩

def equivariantRootReturnDataToRegion (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header)
    (data : EquivariantRootRegionData permutation header fixed) : EquivariantStrongRootedGraph permutation header :=
  ⟨rootReturnDataToRegion vertices data.val,
    root_return_relation_permutation_invariant permutation header fixed data.property.1 data.val.val.snd data.property.2⟩

theorem join_split_equivariant_root_region (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header)
    (graph : EquivariantStrongRootedGraph permutation header) :
    equivariantRootReturnDataToRegion vertices permutation header fixed
      (equivariantRegionToRootReturnData vertices permutation header fixed graph) = graph :=
  Subtype.ext (join_split_root_region vertices graph.val)

theorem split_join_equivariant_root_region (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header)
    (data : EquivariantRootRegionData permutation header fixed) :
    equivariantRegionToRootReturnData vertices permutation header fixed
      (equivariantRootReturnDataToRegion vertices permutation header fixed data) = data :=
  Subtype.ext (split_join_root_region vertices data.val)

def equivariantRootRegionLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header) :
    LabelIso (EquivariantStrongRootedGraph permutation header) (EquivariantRootRegionData permutation header fixed) where
  forward := equivariantRegionToRootReturnData vertices permutation header fixed
  backward := equivariantRootReturnDataToRegion vertices permutation header fixed
  left_inverse := join_split_equivariant_root_region vertices permutation header fixed
  right_inverse := split_join_equivariant_root_region vertices permutation header fixed

theorem equivariant_root_region_data_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation header⟩ =
      finiteCardinality ⟨equivariantRootRegionDataListing vertices permutation header fixed⟩ :=
  cardinality_bijection _ _ (equivariantRegionToRootReturnData vertices permutation header fixed)
    (equivariantRootReturnDataToRegion vertices permutation header fixed)
    (join_split_equivariant_root_region vertices permutation header fixed)
    (split_join_equivariant_root_region vertices permutation header fixed)

theorem actual_fixed_header_region_return_data_count (vertices : FiniteListing V) (permutation : LabelIso V V) :
    ActualFixedHeaderRegionNumber vertices permutation =
      finiteCardinality ⟨equivariantRootRegionDataListing (optionListing vertices) (protectedOptionLabels permutation) none rfl⟩ :=
  equivariant_root_region_data_count (optionListing vertices) (protectedOptionLabels permutation) none rfl

end ReducibleFlow.Formal

