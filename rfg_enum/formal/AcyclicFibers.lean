module
public import RootedTree

@[expose] public section

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {W : Type v}

theorem acyclic_reach_antisymm {E : V → V → Prop} (acyclic : Acyclic E)
    {a b : V} (first : Reach E a b) (second : Reach E b a) : a = b := by
  cases first with
  | refl => rfl
  | @tail p _ path edge => exact False.elim (acyclic p b edge (reach_trans second path))

/-- A path whose endpoints have the same acyclic quotient label cannot
leave that label. Quotient self-steps are explicitly permitted. -/
theorem acyclic_quotient_path_in_fiber {E : V → V → Prop} {F : W → W → Prop}
    (label : V → W) (acyclic : Acyclic F)
    (mapping : ∀ a b, E a b → label a = label b ∨ F (label a) (label b))
    {a b : V} (path : Reach E a b) (same : label b = label a) :
    Reach (inside E (fun v => label v = label a)) a b := by
  induction path with
  | refl => exact .refl
  | @tail p q prefixPath edge ih =>
    have labelEq : label p = label a := by
      rcases mapping p q edge with equal | forward
      · exact equal.trans same
      · have prefixLabel := reach_map_skipping label mapping prefixPath
        exact False.elim (acyclic (label p) (label q) forward (same.symm ▸ prefixLabel))
    exact .tail (ih labelEq) ⟨labelEq, same, edge⟩

theorem acyclic_of_acyclic_fibers {E : V → V → Prop} {F : W → W → Prop}
    (label : V → W) (acyclic : Acyclic F)
    (mapping : ∀ a b, E a b → label a = label b ∨ F (label a) (label b))
    (fibers : ∀ w, Acyclic (inside E (fun v => label v = w))) : Acyclic E := by
  intro a b edge back
  rcases mapping a b edge with same | forward
  · have inFiber := acyclic_quotient_path_in_fiber label acyclic mapping back same
    exact fibers (label b) a b ⟨same, rfl, edge⟩ inFiber
  · exact acyclic (label a) (label b) forward (reach_map_skipping label mapping back)

theorem reach_avoids_vertex_without_incoming {E : V → V → Prop} {x a b : V}
    (noIncoming : ∀ v, ¬ E v x) (startNe : a ≠ x) (path : Reach E a b) :
    Reach (deleteVertex E x) a b := by
  have helper : ∀ v, Reach E a v → v ≠ x ∧ Reach (deleteVertex E x) a v := by
    intro v walk
    induction walk with
    | refl => exact ⟨startNe, .refl⟩
    | @tail p q _ edge ih =>
      have targetNe : q ≠ x := fun same => noIncoming p (same ▸ edge)
      exact ⟨targetNe, .tail ih.2 ⟨ih.1, targetNe, edge⟩⟩
  exact (helper b path).2

theorem reach_to_vertex_without_incoming {E : V → V → Prop} {x a : V}
    (noIncoming : ∀ v, ¬ E v x) (path : Reach E a x) : a = x := by
  cases path with
  | refl => rfl
  | @tail p _ _ edge => exact False.elim (noIncoming p edge)

theorem acyclic_add_source {E : V → V → Prop} {x : V}
    (noIncoming : ∀ v, ¬ E v x) (deleted : Acyclic (deleteVertex E x)) : Acyclic E := by
  intro a b edge back
  have targetNe : b ≠ x := fun same => noIncoming a (same ▸ edge)
  have sourceNe : a ≠ x := by
    intro same
    subst a
    exact targetNe (reach_to_vertex_without_incoming noIncoming back)
  exact deleted a b ⟨sourceNe, targetNe, edge⟩
    (reach_avoids_vertex_without_incoming noIncoming targetNe back)

end ReducibleFlow.Formal

