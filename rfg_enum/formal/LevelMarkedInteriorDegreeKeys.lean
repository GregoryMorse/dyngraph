module
public import LevelMarkedInteriorTargetLabels

@[expose] public section

/-! The actual interior child's degree and return-shot key is exactly
its recursive content key, read on the actual local return subtype. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

include spec in
theorem level_marked_interior_nonreturn_degree (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c)
    (nonroot : a ≠ data.root c) :
    levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret a.val =
      levelActualNonReturnDegree (levelPartialFiberListing listing partition c) (data.content c)
        (levelPartialContentReturn partition ret c) a := by
  let actual := subtypeListing listing (fun v => ret ≠ some v ∧ levelPartialGraftRelation partition data a.val v)
  let content := subtypeListing (levelPartialFiberListing listing partition c)
    (fun b => levelPartialContentReturn partition ret c ≠ some b ∧ data.content c a b)
  let labels := levelMarkedInteriorTargetLabels listing partition data seeds ret spec c a nonroot
  have counts := cardinality_bijection (⟨actual⟩) (⟨content⟩)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing _ actual, cardinality_from_listing _ content, selection_size_listing,
    selection_size_listing] at counts
  exact counts

include spec in
theorem level_marked_interior_return_shot (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c)
    (nonroot : a ≠ data.root c) :
    levelActualReturnShot (levelPartialGraftRelation partition data) ret a.val =
      levelActualReturnShot (data.content c) (levelPartialContentReturn partition ret c) a := by
  apply Bool.eq_iff_iff.mpr
  simp only [levelActualReturnShot, decide_eq_true_eq]
  exact level_marked_interior_return_shot_iff listing partition data seeds ret spec c a nonroot

include spec in
theorem level_marked_interior_refined_key (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c)
    (nonroot : a ≠ data.root c) :
    (levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret a.val,
      levelActualReturnShot (levelPartialGraftRelation partition data) ret a.val) =
    (levelActualNonReturnDegree (levelPartialFiberListing listing partition c) (data.content c)
      (levelPartialContentReturn partition ret c) a,
      levelActualReturnShot (data.content c) (levelPartialContentReturn partition ret c) a) := by
  rw [level_marked_interior_nonreturn_degree listing partition data seeds ret spec c a nonroot,
    level_marked_interior_return_shot listing partition data seeds ret spec c a nonroot]

include spec in
theorem level_marked_interior_full_degree (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c)
    (nonroot : a ≠ data.root c) :
    bipartiteOutDegree listing (levelPartialGraftRelation partition data) a.val =
      bipartiteOutDegree (levelPartialFiberListing listing partition c) (data.content c) a := by
  rw [level_actual_out_degree_split listing (levelPartialGraftRelation partition data) ret a.val,
    level_marked_interior_nonreturn_degree listing partition data seeds ret spec c a nonroot,
    level_marked_interior_return_shot listing partition data seeds ret spec c a nonroot]
  exact (level_actual_out_degree_split (levelPartialFiberListing listing partition c) (data.content c)
    (levelPartialContentReturn partition ret c) a).symm

end ReducibleFlow.Formal

