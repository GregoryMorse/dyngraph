module
public import DAGLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem finite_path_length_bound (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} {xs : List V} (path : Path E a xs b) : xs.length + 1 ≤ vertices.elements.length := by
  have size := (path_vertices_nodup path).length_le_of_subset (fun v _ => vertices.complete v)
  simpa only [List.length_append, List.length_singleton] using size

theorem finite_dag_depth_bound (vertices : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) {root : V} (flow : Flow E root) (v : V) :
    DAGDepth vertices acyclic v + 1 ≤ vertices.elements.length := by
  obtain ⟨xs, path, size⟩ := dag_depth_attained vertices acyclic flow v
  have bound := finite_path_length_bound vertices path
  rw [size] at bound
  exact bound

end ReducibleFlow.Formal

