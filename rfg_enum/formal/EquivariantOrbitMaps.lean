module
public import PermutationOrbitEmbeddings

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def equivariantOrbitMap (first : LabelIso V V) (second : LabelIso W W) (embed : V → W)
    (commutes : ∀ v, embed (first.forward v) = second.forward (embed v)) :
    PermutationOrbit first → PermutationOrbit second :=
  Quotient.lift (fun v => permutationOrbitOf second (embed v))
    (fun _ _ same => permutation_orbit_eq_iff.mpr
      (same_permutation_orbit_embedding_forward first second embed commutes same))

theorem equivariant_orbit_map_injective (first : LabelIso V V) (second : LabelIso W W) (embed : V → W)
    (injective : ∀ {a b}, embed a = embed b → a = b)
    (commutes : ∀ v, embed (first.forward v) = second.forward (embed v))
    {a b : PermutationOrbit first} (same : equivariantOrbitMap first second embed commutes a =
      equivariantOrbitMap first second embed commutes b) : a = b := by
  revert same
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      intro same
      exact permutation_orbit_eq_iff.mpr ((same_permutation_orbit_embedding_iff first second embed injective commutes a b).mp
        (permutation_orbit_eq_iff.mp same))

theorem equivariant_orbit_fiber_surjective (first : LabelIso V V) (second : LabelIso W W) (embed : V → W)
    (commutes : ∀ v, embed (first.forward v) = second.forward (embed v)) (orbit : PermutationOrbit first)
    (target : OrbitVertexFiber second (equivariantOrbitMap first second embed commutes orbit)) :
    ∃ source : OrbitVertexFiber first orbit, embed source.val = target.val := by
  revert target
  induction orbit using Quotient.inductionOn with
  | h a =>
    intro target
    have same : SamePermutationOrbit second (embed a) target.val := permutation_orbit_eq_iff.mp target.property.symm
    obtain ⟨b, represented, path⟩ := permutation_orbit_embedding_lift first second embed commutes a same
    exact ⟨⟨b, permutation_orbit_eq_iff.mpr (same_permutation_orbit_symm path)⟩, represented⟩

noncomputable def equivariantOrbitFiberLabels (first : LabelIso V V) (second : LabelIso W W) (embed : V → W)
    (injective : ∀ {a b}, embed a = embed b → a = b)
    (commutes : ∀ v, embed (first.forward v) = second.forward (embed v)) (orbit : PermutationOrbit first) :
    LabelIso (OrbitVertexFiber first orbit)
      (OrbitVertexFiber second (equivariantOrbitMap first second embed commutes orbit)) where
  forward v := ⟨embed v.val, congrArg (equivariantOrbitMap first second embed commutes) v.property⟩
  backward v := Classical.choose (equivariant_orbit_fiber_surjective first second embed commutes orbit v)
  left_inverse _v := Subtype.ext (injective
    (Classical.choose_spec (equivariant_orbit_fiber_surjective first second embed commutes orbit _)))
  right_inverse v := Subtype.ext
    (Classical.choose_spec (equivariant_orbit_fiber_surjective first second embed commutes orbit v))

def equivariantOrbitLabels (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    LabelIso (PermutationOrbit first) (PermutationOrbit second) where
  forward := equivariantOrbitMap first second labels.forward commutes
  backward := equivariantOrbitMap second first labels.backward
    (conjugate_backward_commutes labels first second commutes)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h v => exact congrArg (permutationOrbitOf first) (labels.left_inverse v)
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h v => exact congrArg (permutationOrbitOf second) (labels.right_inverse v)

noncomputable def PermutationOrbitLength (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) : Nat :=
  finiteCardinality ⟨orbitVertexFiberListing vertices permutation orbit⟩

theorem equivariant_orbit_length_preserved (source : FiniteListing V) (target : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) (embed : V → W)
    (injective : ∀ {a b}, embed a = embed b → a = b)
    (commutes : ∀ v, embed (first.forward v) = second.forward (embed v)) (orbit : PermutationOrbit first) :
    PermutationOrbitLength source first orbit =
      PermutationOrbitLength target second (equivariantOrbitMap first second embed commutes orbit) := by
  let labels := equivariantOrbitFiberLabels first second embed injective commutes orbit
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem permutation_orbit_length_positive (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) : 0 < PermutationOrbitLength vertices permutation orbit := by
  let representative : OrbitVertexFiber permutation orbit :=
    ⟨permutationOrbitRepresentative permutation orbit, permutation_orbit_representative_member permutation orbit⟩
  have member := (orbitVertexFiberListing vertices permutation orbit).complete representative
  rw [PermutationOrbitLength, cardinality_from_listing]
  exact List.length_pos_of_mem member

end ReducibleFlow.Formal

