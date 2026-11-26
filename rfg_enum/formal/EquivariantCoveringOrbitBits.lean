module
public import EquivariantOrbitMaps
public import TaggedPredicateCounting
public import FiniteMarkedSelection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

abbrev EquivariantCoverTagBits (first : LabelIso V V) (second : LabelIso W W)
    (tag : V → W) (required : InvariantPredicate second) :=
  {bits : InvariantPredicate first //
    ∀ head, required.val head → ∃ tail, tag tail = head ∧ bits.val tail}

noncomputable def equivariantCoverTagBitsListing (vertices : FiniteListing V)
    (first : LabelIso V V) (second : LabelIso W W) (tag : V → W)
    (required : InvariantPredicate second) : FiniteListing (EquivariantCoverTagBits first second tag required) :=
  subtypeListing (invariantPredicateListing vertices first) _

theorem equivariant_cover_tag_orbit_iff (first : LabelIso V V) (second : LabelIso W W)
    (tag : V → W) (commutes : ∀ vertex, tag (first.forward vertex) = second.forward (tag vertex))
    (required : InvariantPredicate second) (bits : InvariantPredicate first) :
    (∀ head, required.val head → ∃ tail, tag tail = head ∧ bits.val tail) ↔
      ∀ head : PermutationOrbit second,
        (invariantPredicateOrbitLabels second).forward required head →
          ∃ tail : PermutationOrbit first, equivariantOrbitMap first second tag commutes tail = head ∧
            (invariantPredicateOrbitLabels first).forward bits tail := by
  constructor
  · intro covers head
    induction head using Quotient.inductionOn with
    | h head =>
      intro needed
      obtain ⟨tail, same, selected⟩ := covers head needed
      exact ⟨permutationOrbitOf first tail, congrArg (permutationOrbitOf second) same, selected⟩
  · intro covers head needed
    obtain ⟨tail, same, selected⟩ := covers (permutationOrbitOf second head) needed
    revert same selected
    induction tail using Quotient.inductionOn with
    | h tail =>
      intro same selected
      obtain ⟨original, represented, path⟩ := permutation_orbit_embedding_lift first second tag commutes tail
        (permutation_orbit_eq_iff.mp same)
      exact ⟨original, represented, (invariant_predicate_constant_on_orbit bits path).mp selected⟩

def equivariantCoverTagOrbitLabels (first : LabelIso V V) (second : LabelIso W W)
    (tag : V → W) (commutes : ∀ vertex, tag (first.forward vertex) = second.forward (tag vertex))
    (required : InvariantPredicate second) :
    LabelIso (EquivariantCoverTagBits first second tag required)
      (CoverTagBits (equivariantOrbitMap first second tag commutes)
        ((invariantPredicateOrbitLabels second).forward required)) :=
  markedSubtypeLabels (invariantPredicateOrbitLabels first)
    (fun bits => ∀ head, required.val head → ∃ tail, tag tail = head ∧ bits.val tail)
    (fun bits => ∀ head, (invariantPredicateOrbitLabels second).forward required head →
      ∃ tail, equivariantOrbitMap first second tag commutes tail = head ∧ bits tail)
    (fun bits => (equivariant_cover_tag_orbit_iff first second tag commutes required bits).symm)

theorem equivariant_cover_tag_orbit_count (vertices : FiniteListing V)
    (first : LabelIso V V) (second : LabelIso W W) (tag : V → W)
    (commutes : ∀ vertex, tag (first.forward vertex) = second.forward (tag vertex))
    (required : InvariantPredicate second) :
    finiteCardinality ⟨equivariantCoverTagBitsListing vertices first second tag required⟩ =
      finiteCardinality ⟨coverTagBitsListing (quotientListing vertices (permutationOrbitSetoid first))
        (equivariantOrbitMap first second tag commutes) ((invariantPredicateOrbitLabels second).forward required)⟩ := by
  let labels := equivariantCoverTagOrbitLabels first second tag commutes required
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem equivariant_cover_tag_orbit_witness (first : LabelIso V V) (second : LabelIso W W)
    (tag : V → W) (commutes : ∀ vertex, tag (first.forward vertex) = second.forward (tag vertex))
    (required : InvariantPredicate second) (witness : ∀ head, required.val head → ∃ tail, tag tail = head)
    (head : PermutationOrbit second) :
    (invariantPredicateOrbitLabels second).forward required head →
      ∃ tail : PermutationOrbit first, equivariantOrbitMap first second tag commutes tail = head := by
  induction head using Quotient.inductionOn with
  | h head =>
    intro needed
    obtain ⟨tail, same⟩ := witness head needed
    exact ⟨permutationOrbitOf first tail, congrArg (permutationOrbitOf second) same⟩

noncomputable def EquivariantCoverTagOrbitKernel (vertices : FiniteListing V) (heads : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) (tag : V → W)
    (commutes : ∀ vertex, tag (first.forward vertex) = second.forward (tag vertex))
    (required : InvariantPredicate second) : Nat := by
  classical
  let tails := quotientListing vertices (permutationOrbitSetoid first)
  let classes := quotientListing heads (permutationOrbitSetoid second)
  let orbitTag := equivariantOrbitMap first second tag commutes
  let needed := (invariantPredicateOrbitLabels second).forward required
  exact (classes.elements.map (fun c =>
    if needed c then 2 ^ (tagFiberListing tails orbitTag c).elements.length - 1
    else 2 ^ (tagFiberListing tails orbitTag c).elements.length)).prod

/-- The exponent is the number of source permutation orbits in the
actual target-orbit fiber, not the number of vertices in that fiber. -/
theorem equivariant_cover_tag_bits_kernel_count (vertices : FiniteListing V) (heads : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) (tag : V → W)
    (commutes : ∀ vertex, tag (first.forward vertex) = second.forward (tag vertex))
    (required : InvariantPredicate second) (witness : ∀ head, required.val head → ∃ tail, tag tail = head) :
    finiteCardinality ⟨equivariantCoverTagBitsListing vertices first second tag required⟩ =
      EquivariantCoverTagOrbitKernel vertices heads first second tag commutes required := by
  classical
  exact (equivariant_cover_tag_orbit_count vertices first second tag commutes required).trans
    (@cover_tag_bits_count _ _ (quotientListing vertices (permutationOrbitSetoid first))
      (quotientListing heads (permutationOrbitSetoid second))
      (equivariantOrbitMap first second tag commutes) ((invariantPredicateOrbitLabels second).forward required)
      (fun _ => Classical.propDecidable _)
      (equivariant_cover_tag_orbit_witness first second tag commutes required witness))

end ReducibleFlow.Formal

