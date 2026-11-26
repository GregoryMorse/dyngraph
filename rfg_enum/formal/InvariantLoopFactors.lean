module
public import LoopFactors
public import RootedGraphBurnsideModel
public import InvariantSubsetPermutations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem permutation_invariant_without_loops (permutation : LabelIso V V)
    {edges : V → V → Prop} (invariant : PermutationInvariant permutation edges) :
    PermutationInvariant permutation (withoutLoops edges) := by
  intro a b
  constructor
  · intro edge
    exact ⟨fun same => edge.1 (label_iso_injective permutation same),
      (invariant a b).mp edge.2⟩
  · intro edge
    exact ⟨fun same => edge.1 (congrArg permutation.forward same),
      (invariant a b).mpr edge.2⟩

def allowedInvariantLoopPermutation (permutation : LabelIso V V)
    (forbidden : InvariantPredicate permutation) :
    LabelIso {v // ¬ forbidden.val v} {v // ¬ forbidden.val v} :=
  invariantSubsetPermutation permutation (complementInvariantPredicate permutation forbidden)

theorem decorated_loops_permutation_invariant (permutation : LabelIso V V)
    (forbidden : InvariantPredicate permutation) (edges : V → V → Prop)
    (invariant : PermutationInvariant permutation edges)
    (bits : InvariantPredicate (allowedInvariantLoopPermutation permutation forbidden)) :
    PermutationInvariant permutation (decorateLoops edges forbidden.val bits.val) := by
  intro a b
  constructor
  · intro edge
    rcases edge with edge | ⟨allowed, same, bit⟩
    · exact Or.inl ((invariant a b).mp edge)
    · have nextAllowed : ¬ forbidden.val (permutation.forward a) :=
        fun next => allowed ((forbidden.property a).mpr next)
      exact Or.inr ⟨nextAllowed, congrArg permutation.forward same,
        (bits.property ⟨a, allowed⟩).mp bit⟩
  · intro edge
    rcases edge with edge | ⟨nextAllowed, same, bit⟩
    · exact Or.inl ((invariant a b).mpr edge)
    · have allowed : ¬ forbidden.val a :=
        fun before => nextAllowed ((forbidden.property a).mp before)
      exact Or.inr ⟨allowed, label_iso_injective permutation same,
        (bits.property ⟨a, allowed⟩).mpr bit⟩

abbrev InvariantLoopFiber (permutation : LabelIso V V)
    (Q : (V → V → Prop) → Prop) (forbidden : InvariantPredicate permutation) :=
  {graph : LoopFiber Q forbidden.val // PermutationInvariant permutation graph.val}

abbrev InvariantSimpleCore (permutation : LabelIso V V)
    (Q : (V → V → Prop) → Prop) :=
  {graph : SimpleCoreFamily Q // PermutationInvariant permutation graph.val}

def splitInvariantLoops (permutation : LabelIso V V) (Q : (V → V → Prop) → Prop)
    (forbidden : InvariantPredicate permutation) (graph : InvariantLoopFiber permutation Q forbidden) :
    InvariantSimpleCore permutation Q ×
      InvariantPredicate (allowedInvariantLoopPermutation permutation forbidden) :=
  (⟨(splitLoops graph.val).1, permutation_invariant_without_loops permutation graph.property⟩,
    ⟨(splitLoops graph.val).2, fun v => graph.property v.val v.val⟩)

def joinInvariantLoops (permutation : LabelIso V V) (Q : (V → V → Prop) → Prop)
    (forbidden : InvariantPredicate permutation)
    (data : InvariantSimpleCore permutation Q ×
      InvariantPredicate (allowedInvariantLoopPermutation permutation forbidden)) :
    InvariantLoopFiber permutation Q forbidden :=
  ⟨joinLoops (data.1.val, data.2.val),
    decorated_loops_permutation_invariant permutation forbidden data.1.val.val
      data.1.property data.2⟩

theorem join_split_invariant_loops (permutation : LabelIso V V)
    (Q : (V → V → Prop) → Prop) (forbidden : InvariantPredicate permutation)
    (graph : InvariantLoopFiber permutation Q forbidden) :
    joinInvariantLoops permutation Q forbidden (splitInvariantLoops permutation Q forbidden graph) = graph := by
  apply Subtype.ext
  exact join_split_loops graph.val

theorem split_join_invariant_loops (permutation : LabelIso V V)
    (Q : (V → V → Prop) → Prop) (forbidden : InvariantPredicate permutation)
    (data : InvariantSimpleCore permutation Q ×
      InvariantPredicate (allowedInvariantLoopPermutation permutation forbidden)) :
    splitInvariantLoops permutation Q forbidden (joinInvariantLoops permutation Q forbidden data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst (split_join_loops (data.1.val, data.2.val))
  · apply Subtype.ext
    exact congrArg Prod.snd (split_join_loops (data.1.val, data.2.val))

def invariantLoopSplitLabels (permutation : LabelIso V V) (Q : (V → V → Prop) → Prop)
    (forbidden : InvariantPredicate permutation) :
    LabelIso (InvariantLoopFiber permutation Q forbidden)
      (InvariantSimpleCore permutation Q ×
        InvariantPredicate (allowedInvariantLoopPermutation permutation forbidden)) where
  forward := splitInvariantLoops permutation Q forbidden
  backward := joinInvariantLoops permutation Q forbidden
  left_inverse := join_split_invariant_loops permutation Q forbidden
  right_inverse := split_join_invariant_loops permutation Q forbidden

noncomputable def invariantLoopFiberListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (Q : (V → V → Prop) → Prop)
    (forbidden : InvariantPredicate permutation) :
    FiniteListing (InvariantLoopFiber permutation Q forbidden) :=
  rootedGraphInvariantListing vertices
    (fun edges => Q (withoutLoops edges) ∧ ∀ v, forbidden.val v → ¬ edges v v) permutation

noncomputable def invariantSimpleCoreListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (Q : (V → V → Prop) → Prop) :
    FiniteListing (InvariantSimpleCore permutation Q) :=
  rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ Q edges) permutation

theorem invariant_loop_fiber_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (Q : (V → V → Prop) → Prop)
    (forbidden : InvariantPredicate permutation) :
    (invariantLoopFiberListing vertices permutation Q forbidden).elements.length =
      (invariantSimpleCoreListing vertices permutation Q).elements.length *
        2 ^ (quotientListing (allowedLoopListing vertices forbidden.val)
          (permutationOrbitSetoid (allowedInvariantLoopPermutation permutation forbidden))).elements.length := by
  let allowed := allowedLoopListing vertices forbidden.val
  let loopPermutation := allowedInvariantLoopPermutation permutation forbidden
  let bits := invariantPredicateListing allowed loopPermutation
  let cores := invariantSimpleCoreListing vertices permutation Q
  let labels := invariantLoopSplitLabels permutation Q forbidden
  have counted := bijection_listing_length
    (invariantLoopFiberListing vertices permutation Q forbidden) (productListing cores bits)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have bitCount : bits.elements.length =
      2 ^ (quotientListing allowed (permutationOrbitSetoid loopPermutation)).elements.length :=
    (cardinality_from_listing ⟨bits⟩ bits).symm.trans
      (invariant_predicate_orbit_count allowed loopPermutation)
  have productCount : (productListing cores bits).elements.length =
      cores.elements.length * bits.elements.length := listProduct_length _ _
  exact counted.trans (productCount.trans
    (congrArg (fun count => cores.elements.length * count) bitCount))

theorem invariant_loop_property_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (Q : (V → V → Prop) → Prop)
    (forbidden : InvariantPredicate permutation)
    (invariance : ∀ edges, Q edges ↔
      Q (withoutLoops edges) ∧ ∀ v, forbidden.val v → ¬ edges v v) :
    (rootedGraphInvariantListing vertices Q permutation).elements.length =
      (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ Q edges) permutation).elements.length *
        2 ^ (quotientListing (allowedLoopListing vertices forbidden.val)
          (permutationOrbitSetoid (allowedInvariantLoopPermutation permutation forbidden))).elements.length := by
  let labels : LabelIso {graph : {edges // Q edges} // PermutationInvariant permutation graph.val}
      (InvariantLoopFiber permutation Q forbidden) :=
    { forward := fun graph => ⟨⟨graph.val.val, (invariance graph.val.val).mp graph.val.property⟩,
        graph.property⟩
      backward := fun graph => ⟨⟨graph.val.val, (invariance graph.val.val).mpr graph.val.property⟩,
        graph.property⟩
      left_inverse := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inverse := fun _ => Subtype.ext (Subtype.ext rfl) }
  exact (bijection_listing_length (rootedGraphInvariantListing vertices Q permutation)
    (invariantLoopFiberListing vertices permutation Q forbidden)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (invariant_loop_fiber_factor vertices permutation Q forbidden)

theorem invariant_loop_fiber_cycle_count {I : Type u} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (Q : (V → V → Prop) → Prop)
    (forbidden : InvariantPredicate permutation) (indices : FiniteListing I)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas (allowedInvariantLoopPermutation permutation forbidden) sizes positive) :
    (invariantLoopFiberListing vertices permutation Q forbidden).elements.length =
      (invariantSimpleCoreListing vertices permutation Q).elements.length * 2 ^ indices.elements.length := by
  let labels := cycleAtlasOrbitIndexLabels atlas
  have cycles := bijection_listing_length
    (quotientListing (allowedLoopListing vertices forbidden.val)
      (permutationOrbitSetoid (allowedInvariantLoopPermutation permutation forbidden))) indices
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [invariant_loop_fiber_factor, cycles]

theorem invariant_loop_property_cycle_count {I : Type u} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (Q : (V → V → Prop) → Prop)
    (forbidden : InvariantPredicate permutation)
    (invariance : ∀ edges, Q edges ↔
      Q (withoutLoops edges) ∧ ∀ v, forbidden.val v → ¬ edges v v)
    (indices : FiniteListing I) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas (allowedInvariantLoopPermutation permutation forbidden) sizes positive) :
    (rootedGraphInvariantListing vertices Q permutation).elements.length =
      (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ Q edges) permutation).elements.length *
        2 ^ indices.elements.length := by
  let labels := cycleAtlasOrbitIndexLabels atlas
  have cycles := bijection_listing_length
    (quotientListing (allowedLoopListing vertices forbidden.val)
      (permutationOrbitSetoid (allowedInvariantLoopPermutation permutation forbidden))) indices
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [invariant_loop_property_factor vertices permutation Q forbidden invariance, cycles]

end ReducibleFlow.Formal

