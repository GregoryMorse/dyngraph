module
public import DAGOrbitTransfer

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

/-- The longest-path rank is natural under a graph isomorphism,
even when the two finite listings have unrelated orders. -/
theorem dag_depth_relabel (source : FiniteListing V) (target : FiniteListing W)
    {E : V → V → Prop} {H : W → W → Prop}
    (leftAcyclic : Acyclic E) (rightAcyclic : Acyclic H) (iso : GraphIso E H) (v : V) :
    DAGDepth target rightAcyclic (iso.forward v) = DAGDepth source leftAcyclic v := by
  obtain ⟨a, xs, longest, length⟩ := dag_depth_attained_from_somewhere source leftAcyclic v
  have first := dag_walk_depth_bound target rightAcyclic (iso_walk iso longest)
  simp only [List.length_map, length] at first
  obtain ⟨b, ys, other, otherLength⟩ :=
    dag_depth_attained_from_somewhere target rightAcyclic (iso.forward v)
  have back := iso_walk iso.symm other
  simp only [GraphIso.symm, iso.left_inverse] at back
  have second := dag_walk_depth_bound source leftAcyclic back
  simp only [List.length_map, otherLength] at second
  omega

end ReducibleFlow.Formal

