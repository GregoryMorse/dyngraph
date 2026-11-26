module
public import StandaloneValidHeaderFMMJointCache
public import FlatMarkedShapeIterator

@[expose] public section

/-! Actual depth-first Is shape traversal for the c>=2 core-return branch.
The last-cone branch is a separate outstanding clause, not silently omitted
from a whole-Is claim. Native label budgets are discharged for every shape. -/
namespace ReducibleFlow.Formal
open Classical

def standaloneValidHeaderFMMIsCoreShapeQuery {Other : Type} (n : Nat)
    (shape : List (Nat × Nat) × Nat) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMMarkedSharedCache Other :=
  if 2 ≤ shape.2 then
    standaloneValidHeaderFMMSharedIsCoreQuery shape.1 shape.2
      ((flatMarkedLabelsNative (n - 3) (flatMarkedCoreReturnLabelGroups shape.1 shape.2)).getD 0) table cache
  else (table, cache)

noncomputable def flatMarkedOriginalIsCoreShapeObservation {V : Type}
    (vertices : FiniteListing V) (h x r : V) (shape : List (Nat × Nat) × Nat) (observe : Nat → Int) : Int :=
  if 2 ≤ shape.2 then
    ((flatMarkedOriginalReturnProfileGraphListing vertices h x r shape.1 shape.2).elements.map
      (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum
  else 0

theorem standalone_valid_header_fmm_Is_core_shape_actual_label_graph_models
    {Other V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (shape : List (Nat × Nat) × Nat) (legal : FlatMarkedLiteralShape vertices.elements.length shape.1 shape.2)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (valid : StandaloneValidHeaderFMMJointCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsCoreShapeQuery vertices.elements.length shape table cache).1 observe =
      weightedTableObservation table observe + flatMarkedOriginalIsCoreShapeObservation vertices h x r shape observe ∧
    StandaloneValidHeaderFMMJointCacheModels
      (standaloneValidHeaderFMMIsCoreShapeQuery vertices.elements.length shape table cache).2 := by
  rcases shape with ⟨kg,c⟩
  by_cases core : 2 ≤ c
  · cases kg with
    | nil => exact False.elim (legal.1 rfl)
    | cons pair rest =>
      rcases pair with ⟨k,g⟩
      have native := flat_marked_core_return_original_fixed_allocation_native_count vertices h x r hx hr xr
        ((k,g)::rest) c core legal
      have labelsNative : flatMarkedLabelsNative (vertices.elements.length - 3)
          (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c) =
          some ((flatMarkedLabelsNative (vertices.elements.length - 3)
            (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0) := by
        rw [native]; rfl
      have rows := standalone_valid_header_fmm_shared_Is_core_WHOLE_graph_joint_models
        k g rest c _ core vertices h x r hx hr xr legal labelsNative table cache valid observe
      simpa only [standaloneValidHeaderFMMIsCoreShapeQuery, flatMarkedOriginalIsCoreShapeObservation, ite_eq_left core] using rows
  · simp only [standaloneValidHeaderFMMIsCoreShapeQuery, flatMarkedOriginalIsCoreShapeObservation, ite_eq_right core,
      Int.add_zero]
    exact ⟨True.intro, valid⟩

def standaloneValidHeaderFMMIsCoreShapesQuery {Other : Type} (n : Nat) :
    List (List (Nat × Nat) × Nat) → FiniteWeightedTable Nat → StandaloneValidHeaderFMMMarkedSharedCache Other →
      FiniteWeightedTable Nat × StandaloneValidHeaderFMMMarkedSharedCache Other
  | [], table, cache => (table, cache)
  | shape :: rest, table, cache =>
    let next := standaloneValidHeaderFMMIsCoreShapeQuery n shape table cache
    standaloneValidHeaderFMMIsCoreShapesQuery n rest next.1 next.2

theorem standalone_valid_header_fmm_Is_core_shapes_ordered_graph_models
    {Other V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (shapes : List (List (Nat × Nat) × Nat))
    (legal : ∀ shape ∈ shapes, FlatMarkedLiteralShape vertices.elements.length shape.1 shape.2)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (valid : StandaloneValidHeaderFMMJointCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsCoreShapesQuery vertices.elements.length shapes table cache).1 observe =
      weightedTableObservation table observe +
        (shapes.map (fun shape => flatMarkedOriginalIsCoreShapeObservation vertices h x r shape observe)).sum ∧
    StandaloneValidHeaderFMMJointCacheModels
      (standaloneValidHeaderFMMIsCoreShapesQuery vertices.elements.length shapes table cache).2 := by
  induction shapes generalizing table cache with
  | nil =>
    simp only [standaloneValidHeaderFMMIsCoreShapesQuery, List.map_nil, List.sum_nil, Int.add_zero]
    exact ⟨True.intro, valid⟩
  | cons shape rest ih =>
    have first := standalone_valid_header_fmm_Is_core_shape_actual_label_graph_models vertices h x r hx hr xr shape
      (legal shape List.mem_cons_self) table cache valid observe
    have later := ih (fun shape member => legal shape (List.mem_cons_of_mem _ member))
      (standaloneValidHeaderFMMIsCoreShapeQuery vertices.elements.length shape table cache).1
      (standaloneValidHeaderFMMIsCoreShapeQuery vertices.elements.length shape table cache).2 first.2
    refine ⟨later.1.trans ?_, later.2⟩
    rw [first.1]
    simp only [List.map_cons, List.sum_cons, Int.add_assoc]

def standaloneValidHeaderFMMIsCoreQuery {Other : Type} (s : Nat)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMMarkedSharedCache Other :=
  standaloneValidHeaderFMMIsCoreShapesQuery (s + 2) (flatMarkedShapes (s + 2)) table cache

theorem standalone_valid_header_fmm_Is_core_actual_depth_first_shapes_graph_models
    {Other V : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length = s + 2)
    (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (valid : StandaloneValidHeaderFMMJointCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsCoreQuery s table cache).1 observe =
      weightedTableObservation table observe +
        ((flatMarkedShapes (s + 2)).map (fun shape => flatMarkedOriginalIsCoreShapeObservation vertices h x r shape observe)).sum ∧
    StandaloneValidHeaderFMMJointCacheModels (standaloneValidHeaderFMMIsCoreQuery s table cache).2 := by
  have models := standalone_valid_header_fmm_Is_core_shapes_ordered_graph_models vertices h x r hx hr xr
    (flatMarkedShapes (s + 2)) (fun shape member => by
      rw [size]
      exact (flat_marked_shapes_mem_iff _ shape.1 shape.2).mp member) table cache valid observe
  rw [size] at models
  exact models

theorem standalone_valid_header_fmm_Is_core_shapes_foreign_lookup {Other : Type}
    (n : Nat) (shapes : List (List (Nat × Nat) × Nat)) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (key : String × Nat)
    (notD : key.1 ≠ "d") (notS : key.1 ≠ "s") (notM : key.1 ≠ "m3") :
    (standaloneValidHeaderFMMIsCoreShapesQuery n shapes table cache).2.lookup key = cache.lookup key := by
  induction shapes generalizing table cache with
  | nil => rfl
  | cons shape rest ih =>
    have first : (standaloneValidHeaderFMMIsCoreShapeQuery n shape table cache).2.lookup key = cache.lookup key := by
      unfold standaloneValidHeaderFMMIsCoreShapeQuery
      by_cases core : 2 ≤ shape.2
      · rw [ite_eq_left core]
        exact standalone_valid_header_fmm_shared_Is_core_foreign_lookup _ _ _ _ _ key notD notS notM
      · rw [ite_eq_right core]
    exact (ih _ _).trans first

end ReducibleFlow.Formal

