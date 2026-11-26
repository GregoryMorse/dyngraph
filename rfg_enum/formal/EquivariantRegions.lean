module
public import RegionCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def PermutationInvariant (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b, E a b ↔ E (permutation.forward a) (permutation.forward b)

/-- Invariant literal W-regions, at a specified header. -/
def EquivariantStrongRootedGraph (permutation : LabelIso V V) (h : V) :=
  {graph : StrongRootedGraph V h // PermutationInvariant permutation graph.val}

noncomputable def equivariantStrongRootedGraphListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) : FiniteListing (EquivariantStrongRootedGraph permutation h) :=
  subtypeListing (strongRootedGraphListing vertices h) _

theorem conjugate_backward_commutes (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (w : W) :
    labels.backward (second.forward w) = first.forward (labels.backward w) := by
  apply label_iso_injective labels
  rw [labels.right_inverse, commutes, labels.right_inverse]

theorem transported_permutation_invariant (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    {E : V → V → Prop} (invariant : PermutationInvariant first E) :
    PermutationInvariant second (transportedRelation labels E) := by
  intro a b
  change E (labels.backward a) (labels.backward b) ↔
    E (labels.backward (second.forward a)) (labels.backward (second.forward b))
  rw [conjugate_backward_commutes labels first second commutes a,
    conjugate_backward_commutes labels first second commutes b]
  exact invariant _ _

noncomputable def transportEquivariantRegion {h : V} {j : W} (labels : LabelIso V W)
    (target : FiniteListing W) (roots : labels.forward h = j)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (graph : EquivariantStrongRootedGraph first h) : EquivariantStrongRootedGraph second j :=
  ⟨transportStrongRootedGraph labels target roots graph.val,
    transported_permutation_invariant labels first second commutes graph.property⟩

theorem transport_equivariant_region_roundtrip {h : V} {j : W} (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) (roots : labels.forward h = j)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (graph : EquivariantStrongRootedGraph first h) :
    transportEquivariantRegion labels.symm source (label_iso_backward_root labels roots) second first
      (conjugate_backward_commutes labels first second commutes)
      (transportEquivariantRegion labels target roots first second commutes graph) = graph :=
  Subtype.ext (Subtype.ext (transported_relation_roundtrip labels graph.val.val))

theorem equivariant_region_count_relabel {h : V} {j : W} (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) (roots : labels.forward h = j)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing source first h⟩ =
      finiteCardinality ⟨equivariantStrongRootedGraphListing target second j⟩ := by
  let forward := transportEquivariantRegion labels target roots first second commutes
  let backward := transportEquivariantRegion labels.symm source (label_iso_backward_root labels roots)
    second first (conjugate_backward_commutes labels first second commutes)
  apply cardinality_bijection _ _ forward backward
  · exact transport_equivariant_region_roundtrip labels source target roots first second commutes
  · intro graph
    exact Subtype.ext (Subtype.ext (transported_relation_roundtrip labels.symm graph.val.val))

theorem swap_fixed_labels_commute (permutation : LabelIso V V) {h j : V}
    (firstFixed : permutation.forward h = h) (secondFixed : permutation.forward j = j) (v : V) :
    swapLabels h j (permutation.forward v) = permutation.forward (swapLabels h j v) := by
  classical
  by_cases first : v = h
  · subst v
    rw [firstFixed, swap_labels_first, secondFixed]
  · by_cases second : v = j
    · subst v
      have swapped : swapLabels h j j = h := by simp [swapLabels, first]
      rw [secondFixed, swapped, firstFixed]
    · have notFirst : permutation.forward v ≠ h := by
        intro same
        exact first (label_iso_injective permutation (same.trans firstFixed.symm))
      have notSecond : permutation.forward v ≠ j := by
        intro same
        exact second (label_iso_injective permutation (same.trans secondFixed.symm))
      simp [swapLabels, first, second, notFirst, notSecond]

theorem equivariant_region_fixed_header_independent (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h j : V}
    (firstFixed : permutation.forward h = h) (secondFixed : permutation.forward j = j) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ =
      finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation j⟩ :=
  equivariant_region_count_relabel (swapLabelIso h j) vertices vertices (swap_labels_first h j)
    permutation permutation (swap_fixed_labels_commute permutation firstFixed secondFixed)

def PermutationFixedPoint (permutation : LabelIso V V) := {v : V // permutation.forward v = v}

noncomputable def permutationFixedPointListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (PermutationFixedPoint permutation) :=
  subtypeListing vertices _

def PointedEquivariantRegion (permutation : LabelIso V V) :=
  Sigma (fun h : PermutationFixedPoint permutation => EquivariantStrongRootedGraph permutation h.val)

noncomputable def pointedEquivariantRegionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (PointedEquivariantRegion permutation) :=
  sigmaListing (permutationFixedPointListing vertices permutation)
    (fun h => equivariantStrongRootedGraphListing vertices permutation h.val)

theorem pointed_equivariant_region_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h) :
    finiteCardinality ⟨pointedEquivariantRegionListing vertices permutation⟩ =
      (permutationFixedPointListing vertices permutation).elements.length *
        finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ := by
  have count := cardinality_sigma (permutationFixedPointListing vertices permutation)
    (fun j => ⟨equivariantStrongRootedGraphListing vertices permutation j.val⟩)
    ⟨pointedEquivariantRegionListing vertices permutation⟩
  exact count.trans ((congrArg List.sum (List.map_congr_left (fun j _ =>
    equivariant_region_fixed_header_independent vertices permutation j.property fixed))).trans
      (sum_map_constant _ _))

theorem pointed_equivariant_region_no_fixed_points (vertices : FiniteListing V)
    (permutation : LabelIso V V) (noFixed : ∀ h, permutation.forward h ≠ h) :
    finiteCardinality ⟨pointedEquivariantRegionListing vertices permutation⟩ = 0 :=
  cardinality_empty _ (fun region => noFixed region.fst.val region.fst.property)

/-- The identity-permutation specialization is exactly the already
proved W-family, for all sizes, not only a computed prefix. -/
theorem equivariant_region_identity_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (identity : ∀ v, permutation.forward v = v) (h : V) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ =
      StrongRootNumber vertices.elements.length := by
  have count := cardinality_bijection ⟨equivariantStrongRootedGraphListing vertices permutation h⟩
    ⟨strongRootedGraphListing vertices h⟩ (fun graph => graph.val)
    (fun graph => (⟨graph, by intro a b; rw [identity a, identity b]⟩ : EquivariantStrongRootedGraph permutation h))
    (fun _ => Subtype.ext rfl) (fun _ => rfl)
  exact count.trans (strong_rooted_graph_count_by_size vertices h)

end ReducibleFlow.Formal

