module
public import LevelMarkedFreeTargetLabels

@[expose] public section

/-! Actual free degrees, return-shot bits and complete physical-free
histograms equal the original refined assembly keys. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

include spec in
theorem level_marked_free_nonreturn_degree (f : LevelPartialFree partition) :
    levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret f.val =
      levelFreeBaseDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        data.assembly data.freeEscape (levelPartialAssemblyReturn partition ret) f := by
  let cones := levelPartialRootListing listing partition
  let frees := levelPartialFreeListing listing partition
  let flag := levelPartialAssemblyReturn partition ret
  let actual := subtypeListing listing (fun v => ret ≠ some v ∧ levelPartialGraftRelation partition data f.val v)
  let matrix := subtypeListing (sumListing cones frees) (fun node => LevelPhysicalNode flag node ∧ data.assembly.freeEdges f node)
  let escape := subtypeListing unitListing (fun _ => data.freeEscape f = true)
  let labels := levelMarkedFreeTargetLabels listing partition data seeds ret spec f
  have matrixCount : finiteCardinality ⟨matrix⟩ = levelNonReturnDegree cones frees data.assembly flag f := by
    rw [cardinality_from_listing _ matrix, selection_size_listing, level_nonreturn_degree_full_selection]
  have escapeCount : finiteCardinality ⟨escape⟩ = bitValue (data.freeEscape f) := by
    rw [cardinality_from_listing _ escape, selection_size_listing, selection_size_unit_predicate]
    cases data.freeEscape f <;> simp [bitValue]
  calc
    levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret f.val = finiteCardinality ⟨actual⟩ := by
      rw [cardinality_from_listing _ actual, selection_size_listing]
      rfl
    _ = finiteCardinality ⟨sumListing matrix escape⟩ :=
      cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse
    _ = finiteCardinality ⟨matrix⟩ + finiteCardinality ⟨escape⟩ := cardinality_sum _ _ _
    _ = levelNonReturnDegree cones frees data.assembly flag f + bitValue (data.freeEscape f) := by rw [matrixCount, escapeCount]
    _ = _ := (level_free_base_degree cones frees data.assembly data.freeEscape flag f).symm

include spec in
theorem level_marked_free_return_shot (f : LevelPartialFree partition) :
    levelActualReturnShot (levelPartialGraftRelation partition data) ret f.val =
      levelReturnShot data.assembly (levelPartialAssemblyReturn partition ret) f := by
  apply Bool.eq_iff_iff.mpr
  rw [levelActualReturnShot, decide_eq_true_eq, level_marked_free_return_shot_iff listing partition data seeds ret spec f]
  exact (level_return_shot_iff data.assembly (levelPartialAssemblyReturn partition ret) f).symm

include spec in
theorem level_marked_free_refined_key (f : LevelPartialFree partition) :
    (levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret f.val,
      levelActualReturnShot (levelPartialGraftRelation partition data) ret f.val) =
    levelFreeRefinedKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      data.assembly data.freeEscape (levelPartialAssemblyReturn partition ret) f := by
  rw [level_marked_free_nonreturn_degree listing partition data seeds ret spec f,
    level_marked_free_return_shot listing partition data seeds ret spec f]
  rfl

include spec in
theorem level_marked_free_full_degree (f : LevelPartialFree partition) :
    bipartiteOutDegree listing (levelPartialGraftRelation partition data) f.val =
    levelFreeBaseDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      data.assembly data.freeEscape (levelPartialAssemblyReturn partition ret) f +
      bitValue (levelReturnShot data.assembly (levelPartialAssemblyReturn partition ret) f) := by
  rw [level_actual_out_degree_split listing (levelPartialGraftRelation partition data) ret f.val,
    level_marked_free_nonreturn_degree listing partition data seeds ret spec f,
    level_marked_free_return_shot listing partition data seeds ret spec f]

include spec in
theorem level_marked_free_physical_histogram (tag : Nat × Bool) :
    selectionSize (levelPartialFreeListing listing partition).elements
      (fun f => ret ≠ some f.val ∧
        (levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret f.val,
          levelActualReturnShot (levelPartialGraftRelation partition data) ret f.val) = tag) =
    levelAssemblyPhysicalHistogram (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      data.assembly (levelPartialAssemblyReturn partition ret) ⟨data.freeEscape, spec.freeEscape⟩ tag := by
  unfold levelAssemblyPhysicalHistogram
  apply congrArg (fun selected => selectionSize (levelPartialFreeListing listing partition).elements selected)
  funext f
  apply propext
  rw [level_marked_free_refined_key listing partition data seeds ret spec f]
  exact and_congr (not_congr (level_partial_return_flag_some_iff partition ret f).symm) Iff.rfl

include spec in
theorem level_marked_free_physical_key_list :
    ((levelPartialFreeListing listing partition).elements.filter (fun f => decide (ret ≠ some f.val))).map
      (fun f => (levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret f.val,
        levelActualReturnShot (levelPartialGraftRelation partition data) ret f.val)) =
    ((levelPartialFreeListing listing partition).elements.filter
      (fun f => decide (levelPartialAssemblyReturn partition ret ≠ some f))).map
        (levelFreeRefinedKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
          data.assembly data.freeEscape (levelPartialAssemblyReturn partition ret)) := by
  have physical : (fun f : LevelPartialFree partition => decide (ret ≠ some f.val)) =
      (fun f => decide (levelPartialAssemblyReturn partition ret ≠ some f)) := by
    funext f
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact not_congr (level_partial_return_flag_some_iff partition ret f).symm
  have keys : (fun f : LevelPartialFree partition =>
      (levelActualNonReturnDegree listing (levelPartialGraftRelation partition data) ret f.val,
        levelActualReturnShot (levelPartialGraftRelation partition data) ret f.val)) =
    levelFreeRefinedKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      data.assembly data.freeEscape (levelPartialAssemblyReturn partition ret) :=
    funext (level_marked_free_refined_key listing partition data seeds ret spec)
  rw [physical, keys]

end ReducibleFlow.Formal

