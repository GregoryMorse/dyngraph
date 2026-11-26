module
public import LevelFreeEscapeCounting
public import RetainedForestSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def levelFreePlainClass (data : LevelAssemblyData C F) (ret : Option F) (f : F) : Bool :=
  decide (∃ v, LevelPhysicalNode ret v ∧ data.freeEdges f v)

theorem level_free_plain_class_positive (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (f : F) :
    levelFreePlainClass data ret f = true ↔ levelNonReturnDegree cones frees data ret f ≠ 0 := by
  constructor
  · intro positive zero
    obtain ⟨v, physical, edge⟩ := of_decide_eq_true positive
    exact ((level_nonreturn_degree_zero cones frees data ret f).mp zero) v physical edge
  · intro nonzero
    have emitted : ∃ v, LevelPhysicalNode ret v ∧ data.freeEdges f v := by
      apply Classical.byContradiction
      intro absent
      apply nonzero
      apply (level_nonreturn_degree_zero cones frees data ret f).mpr
      intro v physical edge
      exact absent ⟨v, physical, edge⟩
    exact decide_eq_true emitted

theorem level_free_plain_class_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (f : F) :
    levelFreePlainClass data ret f = false ↔ levelNonReturnDegree cones frees data ret f = 0 := by
  cases bit : levelFreePlainClass data ret f with
  | false =>
    have zero : levelNonReturnDegree cones frees data ret f = 0 := by
      apply Classical.byContradiction
      intro nonzero
      have positive := (level_free_plain_class_positive cones frees data ret f).mpr nonzero
      rw [bit] at positive
      cases positive
    simp [zero]
  | true =>
    have nonzero := (level_free_plain_class_positive cones frees data ret f).mp bit
    simp [nonzero]

noncomputable def levelPlainTerminalWeight (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : Nat :=
  2 ^ selectionSize frees.elements (fun f => levelFreePlainClass data ret f = true)

/-- The literal positive-class population gives exactly the number of
legal own-escape-bit choices, including zero-degree and return frees. -/
theorem level_plain_terminal_escape_count (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :
    finiteCardinality ⟨levelFreeEscapeBitsListing cones frees data ret⟩ =
      levelPlainTerminalWeight frees data ret := by
  rw [level_free_escape_bits_count]
  have flags : (fun f => levelFreePlainClass data ret f = true) =
      (fun f => levelNonReturnDegree cones frees data ret f ≠ 0) :=
    funext (fun f => propext (level_free_plain_class_positive cones frees data ret f))
  rw [levelPlainTerminalWeight, flags]

theorem level_plain_terminal_return_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret)
    (r : F) (selected : ret = some r) :
    levelFreePlainClass assembly.val ret r = false :=
  (level_free_plain_class_zero cones frees assembly.val ret r).mpr
    (level_return_has_zero_nonreturn_degree cones frees allowed ret assembly r selected)

/-- Every accumulated plain key weight is multiplied by exactly the
actual number of own-escape assignments at terminal emission. -/
theorem level_plain_terminal_weighted_escape_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (weight : Int) :
    ((levelFreeEscapeBitsListing cones frees data ret).elements.map (fun _ => weight)).sum =
      (levelPlainTerminalWeight frees data ret : Int) * weight := by
  have count := level_plain_terminal_escape_count cones frees data ret
  have constant := finite_listing_constant_integer (levelFreeEscapeBitsListing cones frees data ret) weight
  rw [count] at constant
  simpa only [Int.mul_comm] using constant

end ReducibleFlow.Formal

