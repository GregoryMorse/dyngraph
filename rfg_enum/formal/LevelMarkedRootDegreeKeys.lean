module
public import LevelMarkedRootTargetLabels
public import SignedColoredPartitionAnchor

@[expose] public section

/-! Actual graph degree and return-shot keys read through the full
non-return target bijection, rather than defined by a desired formula. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

noncomputable def levelActualNonReturnDegree (listing : FiniteListing V) (E : V → V → Prop)
    (ret : Option V) (a : V) : Nat :=
  selectionSize listing.elements (fun b => ret ≠ some b ∧ E a b)

noncomputable def levelActualReturnShot (E : V → V → Prop) (ret : Option V) (a : V) : Bool :=
  decide (∃ r, ret = some r ∧ E a r)

theorem level_actual_out_degree_split (listing : FiniteListing V) (E : V → V → Prop) (ret : Option V) (a : V) :
    bipartiteOutDegree listing E a = levelActualNonReturnDegree listing E ret a + bitValue (levelActualReturnShot E ret a) := by
  unfold bipartiteOutDegree levelActualNonReturnDegree levelActualReturnShot
  rw [selection_size_test_partition (part := fun b => ret = some b)]
  rw [selection_size_unique_bit_indicator listing (fun b => ret = some b ∧ E a b)
    (fun b c first second => Option.some.inj (first.1.symm.trans second.1))]
  by_cases present : ∃ r, ret = some r ∧ E a r <;> simp [present]

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

include spec in
theorem level_marked_root_nonreturn_degree (c : LevelPartialRoot partition) :
    levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret c.val =
      levelConeContentNonReturnDegree listing partition data ret c + bitValue (data.ownEscape c) := by
  let actual := subtypeListing listing (fun v => ret ≠ some v ∧ levelPartialGraftRelation partition data c.val v)
  let contents := subtypeListing (levelPartialFiberListing listing partition c)
    (fun b => ret ≠ some b.val ∧ data.content c (data.root c) b)
  let escape := subtypeListing unitListing (fun _ => data.ownEscape c = true)
  let labels := levelMarkedRootTargetLabels listing partition data seeds ret spec c
  have contentCount : finiteCardinality ⟨contents⟩ = levelConeContentNonReturnDegree listing partition data ret c := by
    rw [cardinality_from_listing _ contents, selection_size_listing]
    rfl
  have escapeCount : finiteCardinality ⟨escape⟩ = bitValue (data.ownEscape c) := by
    rw [cardinality_from_listing _ escape, selection_size_listing, selection_size_unit_predicate]
    cases data.ownEscape c <;> simp [bitValue]
  calc
    levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret c.val =
        finiteCardinality ⟨actual⟩ := by
          rw [cardinality_from_listing _ actual, selection_size_listing]
          rfl
    _ = finiteCardinality ⟨sumListing contents escape⟩ :=
      cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse
    _ = finiteCardinality ⟨contents⟩ + finiteCardinality ⟨escape⟩ := cardinality_sum _ _ _
    _ = _ := by rw [contentCount, escapeCount]

include spec in
theorem level_marked_root_return_shot (c : LevelPartialRoot partition) :
    levelActualReturnShot (levelPartialGraftRelation partition data) ret c.val =
      levelConeContentReturnShot partition data ret c := by
  unfold levelActualReturnShot levelConeContentReturnShot
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact level_marked_root_return_shot_iff listing partition data seeds ret spec c

include spec in
theorem level_marked_root_degree_key (c : LevelPartialRoot partition) :
    levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret c.val =
      levelConeContentDegree listing partition data c - bitValue (levelConeContentReturnShot partition data ret c) +
        bitValue (data.ownEscape c) := by
  rw [level_marked_root_nonreturn_degree listing partition data seeds ret spec c,
    level_cone_content_degree_without_return]

include spec in
theorem level_marked_root_full_degree (c : LevelPartialRoot partition) :
    bipartiteOutDegree listing (levelPartialGraftRelation partition data) c.val =
      levelConeContentDegree listing partition data c + bitValue (data.ownEscape c) := by
  have split := level_actual_out_degree_split listing (levelPartialGraftRelation partition data) ret c.val
  rw [level_marked_root_nonreturn_degree listing partition data seeds ret spec c,
    level_marked_root_return_shot listing partition data seeds ret spec c] at split
  have content := level_cone_content_degree_split listing partition data ret c
  omega

include spec in
theorem level_marked_root_refined_key (c : LevelPartialRoot partition) :
    (levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret c.val,
      levelActualReturnShot (levelPartialGraftRelation partition data) ret c.val) =
    (levelConeContentDegree listing partition data c - bitValue (levelConeContentReturnShot partition data ret c) +
      bitValue (data.ownEscape c), levelConeContentReturnShot partition data ret c) := by
  rw [level_marked_root_degree_key listing partition data seeds ret spec c,
    level_marked_root_return_shot listing partition data seeds ret spec c]

end ReducibleFlow.Formal

