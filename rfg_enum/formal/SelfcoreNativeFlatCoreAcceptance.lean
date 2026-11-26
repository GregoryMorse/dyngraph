module
public import SelfcoreIndependentCoreCriterion
public import FlatMarkedWholeIsNativeCount

@[expose] public section

/-! Native flat cells discharge the literal hierarchy criterion. Whole clean
cells are explicitly required to be singleton; proper descendants are proved
singleton from acyclicity, not declared safe by a grammar hypothesis. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {Q : Type v}
open Classical

theorem selfcore_flat_hierarchy_ALL_proper_regions_singleton
    {E : V → V → Prop} {S T : V → Prop} {root e : V}
    (rootIn : S root) (flat : Acyclic (deleteVertex (inside E S) root))
    (descent : HierarchyDescent E S root T e) (outside : ¬ T root) :
    T=fun a => a=e := by
  rcases descent_uncons descent with ⟨same,_⟩ | ⟨t,d,member,different,entry,certificate,tail⟩
  · subst T
    exact False.elim (outside rootIn)
  · have entryIn := descent_header_in certificate tail
    have singleton : ∀ a,T a → a=t := by
      intro a inside
      have child := descent_subset tail a inside
      exact (acyclic_same_scc_eq flat child.2.2).symm
    have same := singleton e entryIn
    funext a
    exact propext ⟨fun inside => (singleton a inside).trans same.symm,
      fun equal => equal.symm ▸ entryIn⟩

theorem selfcore_native_flat_graph_original_core_shape
    (vertices : FiniteListing V) (root : V) (graph : StrongRootedGraph V root)
    (flat : Acyclic (deleteVertex graph.val root)) (marks : V → Prop) :
    CoreSelfcoreShape (show MarkedStrongState.{u} from
      ⟨V,vertices,graph.val,root,marks,graph.property.1,graph.property.2.2⟩) := by
  intro S e descent outside _clean
  have actual : Acyclic (deleteVertex (inside graph.val (fun _ => True)) root) := by
    simpa only [inside_true_eq] using flat
  exact ⟨e,selfcore_flat_hierarchy_ALL_proper_regions_singleton trivial actual descent outside⟩

theorem selfcore_native_flat_internal_cells_discharge_original_core_criterion
    (vertices : FiniteListing V) {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root : Q) (outer : StrongRootedGraph Q root)
    (data : SingleEntryInflationData outer.val label entry) (marks : V → Prop)
    (singleton : ∀ a,label a=root → a=entry root) (flat : Acyclic (deleteVertex outer.val root))
    (cellFlat : ∀ q,q≠root → Acyclic (deleteVertex (inside data.internal (fun a => label a=q)) (entry q)))
    (wholeClean : ∀ q,q≠root → (∀ a,label a=q → ¬ marks a) → ∀ a,label a=q → a=entry q) :
    CoreSelfcoreShape (selfcoreIndependentInflationState vertices entryIn root outer data marks) := by
  apply (selfcore_independent_inflation_original_core_shape_local_cells_iff vertices entryIn root outer data marks singleton flat).mpr
  intro q different S e descent clean
  rcases descent_top_or_outside descent with ⟨same,entryEq⟩ | outside
  · refine ⟨entry q,?_⟩
    rw [same]
    funext a
    apply propext
    constructor
    · exact wholeClean q different (fun b member => clean b (same.symm ▸ member)) a
    · intro equal; exact equal.symm ▸ entryIn q
  · exact ⟨e,selfcore_flat_hierarchy_ALL_proper_regions_singleton (entryIn q) (cellFlat q different) descent outside⟩

noncomputable def selfcoreNativeFlatMarkedState (vertices : FiniteListing V) (h x r : V)
    (graph : FlatMarkedWholeIsGraph V h x r) : MarkedStrongState.{u} where
  carrier := V
  vertices := vertices
  relation := graph.val.val.val
  header := h
  marks := fun a => a=x
  strong := graph.val.val.property.1
  headerValid := flat_root_reducible vertices.elements vertices.complete (graph.val.val.property.1 h) graph.val.val.property.2.1

theorem selfcore_actual_M_Is_WHOLE_native_graphs_original_core_acceptance
    (vertices : FiniteListing V) (h x r : V) (graph : FlatMarkedWholeIsGraph V h x r) :
    (selfcoreNativeFlatMarkedState vertices h x r graph).AllMarksValid ∧
      CoreSelfcoreShape (selfcoreNativeFlatMarkedState vertices h x r graph) := by
  constructor
  · intro a marked
    change a=x at marked
    exact marked.symm ▸ graph.val.property
  · intro S e descent outside _clean
    have flat : Acyclic (deleteVertex (inside graph.val.val.val (fun _ => True)) h) := by
      simpa only [inside_true_eq] using graph.val.val.property.2.1
    exact ⟨e,selfcore_flat_hierarchy_ALL_proper_regions_singleton trivial flat descent outside⟩

end ReducibleFlow.Formal

