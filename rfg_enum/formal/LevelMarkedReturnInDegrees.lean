module
public import LevelPartialVertexSelection

@[expose] public section

/-! Full literal return in-degree, with entry and all cone/free sources
counted exactly once. A content's full count already includes its entry. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

noncomputable def levelActualReturnInDegree (listing : FiniteListing V) (E : V → V → Prop) (ret : Option V) : Nat :=
  match ret with
  | none => 0
  | some r => graphInDegree listing E r

theorem level_actual_return_in_degree_selection (listing : FiniteListing V) (E : V → V → Prop) (ret : Option V) :
    levelActualReturnInDegree listing E ret =
      selectionSize listing.elements (fun a => levelActualReturnShot E ret a = true) := by
  cases ret with
  | none =>
      simp [levelActualReturnInDegree, levelActualReturnShot, selectionSize]
      have empty : listing.elements.filter (fun _ => false) = [] :=
        List.filter_eq_nil_iff.mpr (by intro a _; simp)
      rw [empty]
      rfl
  | some r =>
      unfold levelActualReturnInDegree graphInDegree
      apply congrArg (fun chosen => selectionSize listing.elements chosen)
      funext a
      apply propext
      simp [levelActualReturnShot]

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (seeds : V → Prop) (ret : Option V) (spec : LevelMarkedDecorationSpec listing partition data seeds ret)

include spec in
theorem level_marked_fiber_return_shot (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c) :
    levelActualReturnShot (levelPartialGraftRelation partition data) ret a.val =
      levelActualReturnShot (data.content c) (levelPartialContentReturn partition ret c) a := by
  by_cases root : a = data.root c
  · subst a
    have value : (data.root c).val = c.val := congrArg Subtype.val (spec.roots c)
    rw [value, level_marked_root_return_shot listing partition data seeds ret spec c]
    exact (congrArg Prod.snd (level_partial_content_root_key listing partition data ret c)).symm
  · exact level_marked_interior_return_shot listing partition data seeds ret spec c a root

include spec in
theorem level_marked_fiber_return_in_degree (c : LevelPartialRoot partition) :
    selectionSize (levelPartialFiberListing listing partition c).elements
      (fun a => levelActualReturnShot (levelPartialGraftRelation partition data) ret a.val = true) =
    levelActualReturnInDegree (levelPartialFiberListing listing partition c) (data.content c)
      (levelPartialContentReturn partition ret c) := by
  rw [level_actual_return_in_degree_selection]
  apply congrArg (fun chosen => selectionSize (levelPartialFiberListing listing partition c).elements chosen)
  funext a
  rw [level_marked_fiber_return_shot listing partition data seeds ret spec c a]

include spec in
theorem level_marked_free_return_in_degree :
    selectionSize (levelPartialFreeListing listing partition).elements
      (fun f => levelActualReturnShot (levelPartialGraftRelation partition data) ret f.val = true) =
    (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      data.assembly (levelPartialAssemblyReturn partition ret)).2.1 := by
  have flags : (fun f : LevelPartialFree partition =>
      levelActualReturnShot (levelPartialGraftRelation partition data) ret f.val = true) =
    (fun f => levelReturnShot data.assembly (levelPartialAssemblyReturn partition ret) f = true) := by
    funext f
    rw [level_marked_free_return_shot listing partition data seeds ret spec f]
  rw [flags]
  cases levelPartialAssemblyReturn partition ret <;> simp [levelReturnShot, levelAssemblyPlainKey, selectionSize]

include spec in
theorem level_marked_return_in_degree_decomposition :
    levelActualReturnInDegree listing (levelPartialGraftRelation partition data) ret =
    bitValue ((levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      data.assembly (levelPartialAssemblyReturn partition ret)).2.2) +
    ((levelPartialRootListing listing partition).elements.map (fun c =>
      levelActualReturnInDegree (levelPartialFiberListing listing partition c) (data.content c)
        (levelPartialContentReturn partition ret c))).sum +
    (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      data.assembly (levelPartialAssemblyReturn partition ret)).2.1 := by
  have split := level_partial_vertex_selection_split listing partition
    (fun a => levelActualReturnShot (levelPartialGraftRelation partition data) ret a = true)
  rw [← level_actual_return_in_degree_selection] at split
  have entry : @ite Nat (levelActualReturnShot (levelPartialGraftRelation partition data) ret h = true)
      (Classical.propDecidable _) 1 0 =
      bitValue ((levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        data.assembly (levelPartialAssemblyReturn partition ret)).2.2) := by
    rw [level_marked_entry_return_direct listing partition data seeds ret spec]
    cases (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      data.assembly (levelPartialAssemblyReturn partition ret)).2.2 <;> simp [bitValue]
  rw [entry, level_marked_free_return_in_degree listing partition data seeds ret spec] at split
  have fibers := level_marked_fiber_return_in_degree listing partition data seeds ret spec
  simp only [fibers] at split
  exact split

end ReducibleFlow.Formal

