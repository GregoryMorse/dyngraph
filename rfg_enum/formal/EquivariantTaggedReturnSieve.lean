module
public import TaggedReturnPopulationSieve
public import EquivariantCoveringOrbitBits
public import EquivariantPointedDecorationReindexing
public import EquivariantPartitionSinkCoverage

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {C : Type w} {H : Type z}

noncomputable def InvariantPredicateOrbitSize (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) : Nat :=
  selectionSize (quotientListing vertices (permutationOrbitSetoid permutation)).elements
    ((invariantPredicateOrbitLabels permutation).forward selected)

theorem invariant_tag_pullback_orbits (first : LabelIso V V) (second : LabelIso C C)
    (tag : V → C) (commutes : ∀ v, tag (first.forward v) = second.forward (tag v))
    (selected : InvariantPredicate second) :
    (invariantPredicateOrbitLabels first).forward (ownerPullbackInvariantPredicate tag first second commutes selected) =
      fun orbit => (invariantPredicateOrbitLabels second).forward selected
        (equivariantOrbitMap first second tag commutes orbit) := by
  funext orbit
  induction orbit using Quotient.inductionOn with
  | h v => rfl

abbrev EquivariantTaggedReturnAssembly (first : LabelIso V V) (second : LabelIso C C)
    (tag : V → C) (needed : H → InvariantPredicate second) :=
  Sigma (fun header : H => EquivariantCoverTagBits first second tag (needed header))

noncomputable def equivariantTaggedReturnAssemblyListing (vertices : FiniteListing V) (headers : FiniteListing H)
    (first : LabelIso V V) (second : LabelIso C C) (tag : V → C)
    (needed : H → InvariantPredicate second) : FiniteListing (EquivariantTaggedReturnAssembly first second tag needed) :=
  sigmaListing headers (fun header => equivariantCoverTagBitsListing vertices first second tag (needed header))

def equivariantTaggedReturnOrbitLabels (first : LabelIso V V) (second : LabelIso C C)
    (tag : V → C) (commutes : ∀ v, tag (first.forward v) = second.forward (tag v))
    (needed : H → InvariantPredicate second) :
    LabelIso (EquivariantTaggedReturnAssembly first second tag needed)
      (TaggedReturnAssembly (equivariantOrbitMap first second tag commutes)
        (fun header => (invariantPredicateOrbitLabels second).forward (needed header))) :=
  sigmaFiberwiseLabels _ _ (fun header => equivariantCoverTagOrbitLabels first second tag commutes (needed header))

theorem invariant_header_mark_orbit_count (headers : FiniteListing H) (permutation : LabelIso C C)
    (needed : H → InvariantPredicate permutation) (selected : InvariantPredicate permutation) :
    finiteCardinality ⟨subtypeListing headers (fun header => ∀ c, selected.val c → (needed header).val c)⟩ =
      finiteCardinality ⟨subtypeListing headers (fun header => ∀ orbit : PermutationOrbit permutation,
        (invariantPredicateOrbitLabels permutation).forward selected orbit →
          (invariantPredicateOrbitLabels permutation).forward (needed header) orbit)⟩ :=
  cardinality_bijection _ _
    (fun header => ⟨header.val, (invariant_predicate_implication_orbit_iff permutation selected (needed header.val)).mp header.property⟩)
    (fun header => ⟨header.val, (invariant_predicate_implication_orbit_iff permutation selected (needed header.val)).mpr header.property⟩)
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)

/-- The signed sum counts one sign per marked target cycle and one free
bit per unmarked source cycle. It retains the actual header population
and selected intersections, rather than assuming independent events. -/
theorem equivariant_tagged_return_assembly_signed_sieve (vertices : FiniteListing V)
    (heads : FiniteListing C) (headers : FiniteListing H)
    (first : LabelIso V V) (second : LabelIso C C) (tag : V → C)
    (commutes : ∀ v, tag (first.forward v) = second.forward (tag v))
    (needed : H → InvariantPredicate second) :
    (finiteCardinality ⟨equivariantTaggedReturnAssemblyListing vertices headers first second tag needed⟩ : Int) =
      ((invariantPredicateListing heads second).elements.map (fun selected =>
        AlternatingSign (InvariantPredicateOrbitSize heads second selected) *
          (finiteCardinality ⟨subtypeListing headers (fun header => ∀ c, selected.val c → (needed header).val c)⟩ : Int) *
            (2 ^ ((quotientListing vertices (permutationOrbitSetoid first)).elements.length -
              InvariantPredicateOrbitSize vertices first
                (ownerPullbackInvariantPredicate tag first second commutes selected)) : Nat))).sum := by
  classical
  let sourceOrbits := quotientListing vertices (permutationOrbitSetoid first)
  let targetOrbits := quotientListing heads (permutationOrbitSetoid second)
  let orbitTag := equivariantOrbitMap first second tag commutes
  let orbitNeeded := fun header => (invariantPredicateOrbitLabels second).forward (needed header)
  let labels := equivariantTaggedReturnOrbitLabels first second tag commutes needed
  have bridge := cardinality_bijection
    ⟨equivariantTaggedReturnAssemblyListing vertices headers first second tag needed⟩
    ⟨taggedReturnAssemblyListing sourceOrbits headers orbitTag orbitNeeded⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have sieve := tagged_return_assembly_signed_sieve sourceOrbits headers targetOrbits orbitTag orbitNeeded
  have elements : (predicateListing targetOrbits.elements targetOrbits.complete).elements =
      predicateCandidates targetOrbits.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup targetOrbits.nodup)
  have transported := weighted_sum_relabel_integer (invariantPredicateListing heads second)
    (predicateListing targetOrbits.elements targetOrbits.complete) (invariantPredicateOrbitLabels second)
    (fun selected => AlternatingSign (InvariantPredicateOrbitSize heads second selected) *
      (finiteCardinality ⟨subtypeListing headers (fun header => ∀ c, selected.val c → (needed header).val c)⟩ : Int) *
        (2 ^ (sourceOrbits.elements.length - InvariantPredicateOrbitSize vertices first
          (ownerPullbackInvariantPredicate tag first second commutes selected)) : Nat))
    (fun selected => AlternatingSign (selectionSize targetOrbits.elements selected) *
      (finiteCardinality ⟨subtypeListing headers (fun header => ∀ orbit, selected orbit → orbitNeeded header orbit)⟩ : Int) *
        (2 ^ (sourceOrbits.elements.length - selectionSize sourceOrbits.elements (fun orbit => selected (orbitTag orbit))) : Nat))
    (by
      intro selected
      unfold InvariantPredicateOrbitSize
      rw [invariant_header_mark_orbit_count headers second needed selected,
        invariant_tag_pullback_orbits first second tag commutes selected]
      rfl)
  rw [elements] at transported
  exact (congrArg (fun count : Nat => (count : Int)) bridge).trans (sieve.trans transported.symm)

end ReducibleFlow.Formal

