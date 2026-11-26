module
public import CycleProfileEdgeKernel

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z t i j
variable {V : Type u} {W : Type w} {U : Type z} {T : Type t} {I : Type i} {J : Type j}

def pairLabelIso (first : LabelIso V U) (second : LabelIso W T) : LabelIso (V × W) (U × T) where
  forward := fun v => (first.forward v.fst, second.forward v.snd)
  backward := fun v => (first.backward v.fst, second.backward v.snd)
  left_inverse := fun v => Prod.ext (first.left_inverse v.fst) (second.left_inverse v.snd)
  right_inverse := fun v => Prod.ext (first.right_inverse v.fst) (second.right_inverse v.snd)

abbrev InvariantBipartiteEdges (leftPermutation : LabelIso V V) (rightPermutation : LabelIso W W) :=
  {E : V → W → Prop // ∀ a b, E a b ↔ E (leftPermutation.forward a) (rightPermutation.forward b)}

def bipartiteEdgePredicateLabels (leftPermutation : LabelIso V V) (rightPermutation : LabelIso W W) :
    LabelIso (InvariantBipartiteEdges leftPermutation rightPermutation)
      (InvariantPredicate (leftPermutation.product rightPermutation)) where
  forward := fun edges => ⟨fun pair => edges.val pair.fst pair.snd, fun pair => edges.property pair.fst pair.snd⟩
  backward := fun predicate => ⟨fun a b => predicate.val (a, b), fun a b => predicate.property (a, b)⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

noncomputable def invariantBipartiteEdgeListing (left : FiniteListing V) (right : FiniteListing W)
    (leftPermutation : LabelIso V V) (rightPermutation : LabelIso W W) :
    FiniteListing (InvariantBipartiteEdges leftPermutation rightPermutation) :=
  listingViaLabels (bipartiteEdgePredicateLabels leftPermutation rightPermutation)
    (invariantPredicateListing (productListing left right) (leftPermutation.product rightPermutation))

theorem invariant_bipartite_edge_predicate_count (left : FiniteListing V) (right : FiniteListing W)
    (leftPermutation : LabelIso V V) (rightPermutation : LabelIso W W) :
    finiteCardinality ⟨invariantBipartiteEdgeListing left right leftPermutation rightPermutation⟩ =
      finiteCardinality ⟨invariantPredicateListing (productListing left right) (leftPermutation.product rightPermutation)⟩ := by
  let labels := bipartiteEdgePredicateLabels leftPermutation rightPermutation
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- The manuscript's free invariant cross-edge kernel, on literal
source/target vertices and arbitrary conjugating cycle-atlas labels. -/
theorem invariant_bipartite_edge_cycle_kernel (left : FiniteListing V) (right : FiniteListing W)
    (leftPermutation : LabelIso V V) (rightPermutation : LabelIso W W)
    (leftIndices : FiniteListing I) (rightIndices : FiniteListing J)
    (leftSizes : I → Nat) (leftPositive : ∀ k, 0 < leftSizes k)
    (rightSizes : J → Nat) (rightPositive : ∀ k, 0 < rightSizes k)
    (leftAtlas : PermutationCycleAtlas leftPermutation leftSizes leftPositive)
    (rightAtlas : PermutationCycleAtlas rightPermutation rightSizes rightPositive) :
    finiteCardinality ⟨invariantBipartiteEdgeListing left right leftPermutation rightPermutation⟩ =
      2 ^ CycleEdgeKernel leftIndices rightIndices leftSizes rightSizes := by
  have relabeled := invariant_predicate_count_relabel (pairLabelIso leftAtlas.labels rightAtlas.labels)
    (productListing left right)
    (productListing (sigmaListing leftIndices (fun k => finListing (leftSizes k)))
      (sigmaListing rightIndices (fun k => finListing (rightSizes k))))
    (leftPermutation.product rightPermutation)
    (cycleProfileEdgePermutation leftSizes leftPositive rightSizes rightPositive)
    (fun v => Prod.ext (leftAtlas.commutes v.fst) (rightAtlas.commutes v.snd))
  exact (invariant_bipartite_edge_predicate_count left right leftPermutation rightPermutation).trans
    (relabeled.trans (cycle_profile_invariant_edge_count leftIndices rightIndices leftSizes leftPositive rightSizes rightPositive))

end ReducibleFlow.Formal

