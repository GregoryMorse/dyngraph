module
public import DAGCoverage
public import GraphIso

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

/-- Avoidance of every distinguished cone is invariant under a literal
graph isomorphism that carries the distinguished-node predicate. -/
theorem iso_cone_avoid_coverage {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (root : V) (sourceCones : V → Prop) (targetCones : W → Prop)
    (marked : ∀ v, targetCones (iso.forward v) ↔ sourceCones v)
    (coverage : ConeAvoidCoverage E root sourceCones) :
    ConeAvoidCoverage F (iso.forward root) targetCones := by
  refine ⟨iso_flow iso coverage.1, ?_⟩
  intro i cone v different
  have oldCone : sourceCones (iso.backward i) :=
    (marked (iso.backward i)).mp (by simpa only [iso.right_inverse] using cone)
  have oldDifferent : iso.backward v ≠ iso.backward i := by
    intro same
    exact different (by simpa only [iso.right_inverse] using congrArg iso.forward same)
  have path := (iso_reach_iff (iso.deleted (iso.backward i))).mp
    (coverage.2 (iso.backward i) oldCone (iso.backward v) oldDifferent)
  change Reach (deleteVertex F (iso.forward (iso.backward i))) (iso.forward root)
    (iso.forward (iso.backward v)) at path
  simpa only [iso.right_inverse] using path

theorem iso_cone_avoid_coverage_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (root : V) (sourceCones : V → Prop) (targetCones : W → Prop)
    (marked : ∀ v, targetCones (iso.forward v) ↔ sourceCones v) :
    ConeAvoidCoverage E root sourceCones ↔ ConeAvoidCoverage F (iso.forward root) targetCones := by
  constructor
  · exact iso_cone_avoid_coverage iso root sourceCones targetCones marked
  · intro coverage
    have back := iso_cone_avoid_coverage iso.symm (iso.forward root) targetCones sourceCones
      (fun w => (marked (iso.backward w)).symm.trans (by rw [iso.right_inverse])) coverage
    simpa only [GraphIso.symm, iso.left_inverse] using back

end ReducibleFlow.Formal

