module
public import LevelAssemblyDegreeKeys

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

abbrev LevelFreeEscapeBits (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :=
  {escape : F → Bool // LevelFreeEscapeRule cones frees data ret escape}

noncomputable def levelFreeEscapeBitsListing (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : FiniteListing (LevelFreeEscapeBits cones frees data ret) :=
  subtypeListing (functionListing frees boolListing false) (LevelFreeEscapeRule cones frees data ret)

noncomputable def levelFreeEscapePredicateLabels (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :
    LabelIso (LevelFreeEscapeBits cones frees data ret)
      (CoverPredicate (fun f => levelNonReturnDegree cones frees data ret f = 0)) where
  forward := fun escape => ⟨fun f => escape.val f = true, escape.property⟩
  backward := fun cover => ⟨fun f => decide (cover.val f), fun f zero => by
    simp [cover.property f zero]⟩
  left_inverse := by
    intro escape
    apply Subtype.ext
    funext f
    cases shape : escape.val f <;> simp [shape]
  right_inverse := by
    intro cover
    apply Subtype.ext
    funext f
    exact propext (by simp)

theorem level_free_escape_bits_count (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :
    finiteCardinality ⟨levelFreeEscapeBitsListing cones frees data ret⟩ =
      2 ^ selectionSize frees.elements (fun f => levelNonReturnDegree cones frees data ret f ≠ 0) := by
  let labels := levelFreeEscapePredicateLabels cones frees data ret
  rw [cardinality_bijection _ ⟨coverPredicateListing frees
    (fun f => levelNonReturnDegree cones frees data ret f = 0)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse, cover_predicate_count]
  have split := selection_size_complement frees.elements
    (fun f => levelNonReturnDegree cones frees data ret f = 0)
  change selectionSize frees.elements (fun f => levelNonReturnDegree cones frees data ret f ≠ 0) +
    selectionSize frees.elements (fun f => levelNonReturnDegree cones frees data ret f = 0) =
      frees.elements.length at split
  have exponent : frees.elements.length - selectionSize frees.elements
      (fun f => levelNonReturnDegree cones frees data ret f = 0) =
        selectionSize frees.elements (fun f => levelNonReturnDegree cones frees data ret f ≠ 0) := by
    omega
  rw [exponent]

abbrev LevelFreeEscapeDegreeBits (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (s : Nat) :=
  {escape : LevelFreeEscapeBits cones frees data ret //
    selectionSize frees.elements (fun f => escape.val f = true) = s}

noncomputable def levelFreeEscapeDegreeBitsListing (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (s : Nat) :
    FiniteListing (LevelFreeEscapeDegreeBits cones frees data ret s) :=
  subtypeListing (levelFreeEscapeBitsListing cones frees data ret) _

noncomputable def levelFreeEscapeDegreeLabels (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (s : Nat) :
    LabelIso (LevelFreeEscapeDegreeBits cones frees data ret s)
      (DegreeCover frees (fun f => levelNonReturnDegree cones frees data ret f = 0) s) where
  forward := fun escape => ⟨(levelFreeEscapePredicateLabels cones frees data ret).forward escape.val,
    escape.property⟩
  backward := fun cover => ⟨(levelFreeEscapePredicateLabels cones frees data ret).backward cover.val, by
    change selectionSize frees.elements (fun f => decide (cover.val.val f) = true) = s
    have flags : (fun f => decide (cover.val.val f) = true) = cover.val.val := by
      funext f
      exact propext (by simp)
    rw [flags]
    exact cover.property⟩
  left_inverse := fun escape => Subtype.ext
    ((levelFreeEscapePredicateLabels cones frees data ret).left_inverse escape.val)
  right_inverse := fun cover => Subtype.ext
    ((levelFreeEscapePredicateLabels cones frees data ret).right_inverse cover.val)

theorem level_free_escape_degree_bits_count (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (s : Nat) :
    finiteCardinality ⟨levelFreeEscapeDegreeBitsListing cones frees data ret s⟩ =
      if selectionSize frees.elements (fun f => levelNonReturnDegree cones frees data ret f = 0) ≤ s then
        Binomial (selectionSize frees.elements (fun f => levelNonReturnDegree cones frees data ret f ≠ 0))
          (s - selectionSize frees.elements (fun f => levelNonReturnDegree cones frees data ret f = 0))
      else 0 := by
  let labels := levelFreeEscapeDegreeLabels cones frees data ret s
  rw [cardinality_bijection _ ⟨degreeCoverListing frees
    (fun f => levelNonReturnDegree cones frees data ret f = 0) s⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse, degree_cover_count]
  have split := selection_size_complement frees.elements
    (fun f => levelNonReturnDegree cones frees data ret f = 0)
  change selectionSize frees.elements (fun f => levelNonReturnDegree cones frees data ret f ≠ 0) +
    selectionSize frees.elements (fun f => levelNonReturnDegree cones frees data ret f = 0) =
      frees.elements.length at split
  have exponent : frees.elements.length - selectionSize frees.elements
      (fun f => levelNonReturnDegree cones frees data ret f = 0) =
        selectionSize frees.elements (fun f => levelNonReturnDegree cones frees data ret f ≠ 0) := by
    omega
  rw [exponent]

end ReducibleFlow.Formal

