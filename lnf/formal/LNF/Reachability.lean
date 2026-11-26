module

public import Graph

public section

/-! Shared directed-walk semantics, using the enumeration development's
kernel-checked graph foundations. -/

set_option autoImplicit false

namespace LNF

open ReducibleFlow.Formal

universe u
variable {V : Type u}

@[expose] def insertEdge (E : V → V → Prop) (x y a b : V) : Prop :=
  E a b ∨ (a = x ∧ b = y)

@[expose] def removeEdge (E : V → V → Prop) (x y a b : V) : Prop :=
  E a b ∧ ¬ (a = x ∧ b = y)

/-- Replace each step by a walk in another relation. -/
theorem reach_simulate {E F : V → V → Prop} {a b : V}
    (replace : ∀ p q, E p q → Reach F p q) (walk : Reach E a b) :
    Reach F a b := by
  induction walk with
  | refl => exact Reach.refl
  | @tail p q _ edge ih => exact reach_trans ih (replace p q edge)

/-- A shortcut already realized by a walk adds no reachability. -/
theorem reach_insert_iff {E : V → V → Prop} {x y a b : V}
    (replacement : Reach E x y) :
    Reach (insertEdge E x y) a b ↔ Reach E a b := by
  constructor
  · apply reach_simulate
    intro p q edge
    rcases edge with old | ⟨rfl, rfl⟩
    · exact reach_edge old
    · exact replacement
  · exact reach_mono (fun _ _ edge => Or.inl edge)

/-- Removing a shortcut preserves reachability if its replacement survives. -/
theorem reach_remove_iff {E : V → V → Prop} {x y a b : V}
    (replacement : Reach (removeEdge E x y) x y) :
    Reach (removeEdge E x y) a b ↔ Reach E a b := by
  constructor
  · exact reach_mono (fun _ _ edge => edge.1)
  · apply reach_simulate
    intro p q edge
    by_cases same : p = x ∧ q = y
    · rcases same with ⟨rfl, rfl⟩
      exact replacement
    · exact reach_edge ⟨edge, same⟩

/-- The last traversal of the inserted edge separates an old suffix. -/
theorem reach_insert_cases {E : V → V → Prop} {x y a b : V}
    (walk : Reach (insertEdge E x y) a b) :
    Reach E a b ∨
      (Reach (insertEdge E x y) a x ∧ Reach E y b) := by
  induction walk with
  | refl => exact Or.inl Reach.refl
  | @tail p q history edge ih =>
    rcases edge with old | ⟨rfl, rfl⟩
    · rcases ih with unchanged | ⟨before, after⟩
      · exact Or.inl (Reach.tail unchanged old)
      · exact Or.inr ⟨before, Reach.tail after old⟩
    · exact Or.inr ⟨history, Reach.refl⟩

/-- Backward reachability restricted to a specified subtree or region. -/
@[expose] def LocalBody (E : V → V → Prop) (P : V → Prop) (h w : V) : Prop :=
  P w ∧ Reach (inside E P) w h

theorem localBody_mono {E F : V → V → Prop} {P : V → Prop} {h w : V}
    (subset : ∀ a b, E a b → F a b) (member : LocalBody E P h w) :
    LocalBody F P h w :=
  ⟨member.1, reach_mono (fun _ _ edge => ⟨edge.1, edge.2.1,
    subset _ _ edge.2.2⟩) member.2⟩

/-- Every walk after one edge insertion is realized by at most one use
of that edge between an old prefix and an old suffix. -/
theorem reach_insert_decomposition {E : V → V → Prop} {source target a b : V} :
    Reach (insertEdge E source target) a b ↔
      Reach E a b ∨ (Reach E a source ∧ Reach E target b) := by
  constructor
  · intro walk
    induction walk with
    | refl => exact Or.inl Reach.refl
    | @tail p q _ edge ih =>
      rcases edge with old | ⟨atSource, atTarget⟩
      · rcases ih with unchanged | ⟨before, after⟩
        · exact Or.inl (Reach.tail unchanged old)
        · exact Or.inr ⟨before, Reach.tail after old⟩
      · subst p
        subst q
        rcases ih with before | ⟨before, _⟩
        · exact Or.inr ⟨before, Reach.refl⟩
        · exact Or.inr ⟨before, Reach.refl⟩
  · rintro (old | ⟨before, after⟩)
    · exact reach_mono (fun _ _ edge => Or.inl edge) old
    · exact reach_trans (Reach.tail (reach_mono (fun _ _ edge => Or.inl edge) before)
        (Or.inr ⟨rfl, rfl⟩)) (reach_mono (fun _ _ edge => Or.inl edge) after)

theorem inside_insert_eq (E : V → V → Prop) (region : V → Prop) (source target : V)
    (sourceInside : region source) (targetInside : region target) :
    inside (insertEdge E source target) region = insertEdge (inside E region) source target := by
  funext a b
  apply propext
  constructor
  · rintro ⟨left, right, old | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨left, right, old⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (old | ⟨rfl, rfl⟩)
    · exact ⟨old.1, old.2.1, Or.inl old.2.2⟩
    · exact ⟨sourceInside, targetInside, Or.inr ⟨rfl, rfl⟩⟩

/-- If the walk cannot reach the removed vertex from its start, every
prefix of the walk avoids that vertex. -/
theorem reach_avoid_if_no_prefix (E : V → V → Prop) (start removed target : V)
    (walk : Reach E start target) (noPrefix : ¬ Reach E start removed) :
    Reach (deleteVertex E removed) start target := by
  induction walk with
  | refl => exact Reach.refl
  | @tail a b history edge ih =>
    have sourceDifferent : a ≠ removed := by
      intro same
      subst a
      exact noPrefix history
    have targetDifferent : b ≠ removed := by
      intro same
      subst b
      exact noPrefix (Reach.tail history edge)
    exact Reach.tail ih ⟨sourceDifferent, targetDifferent, edge⟩

theorem inside_insert_off_target (E : V → V → Prop) (region : V → Prop) (source target : V)
    (outside : ¬ region target) : inside (insertEdge E source target) region = inside E region := by
  funext a b
  apply propext
  constructor
  · rintro ⟨left, right, old | ⟨rfl, rfl⟩⟩
    · exact ⟨left, right, old⟩
    · exact False.elim (outside right)
  · intro old
    exact ⟨old.1, old.2.1, Or.inl old.2.2⟩

end LNF

namespace LNF

open ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Restrict a walk to a region certified by each vertex's suffix to a fixed endpoint. -/
theorem reach_inside_of_returns (E : V → V → Prop) (region replacement : V → Prop) (head : V)
    (good : ∀ v, region v → Reach (inside E region) v head → replacement v)
    {a b : V} (walk : Reach (inside E region) a b) (returns : Reach (inside E region) b head) :
    Reach (inside E replacement) a b := by
  induction walk with
  | refl => exact Reach.refl
  | @tail p q _ edge ih =>
    have previousReturns := reach_trans (reach_edge edge) returns
    exact Reach.tail (ih previousReturns)
      ⟨good p edge.1 previousReturns, good q edge.2.1 returns, edge.2.2⟩

end LNF

namespace LNF
open ReducibleFlow.Formal
universe u
variable {V : Type u}

theorem inside_insert_off_source (E : V → V → Prop) (region : V → Prop) (source target : V)
    (outside : ¬ region source) :
    inside (insertEdge E source target) region = inside E region := by
  funext a b
  apply propext
  constructor
  · rintro ⟨ra, rb, old | ⟨rfl, rfl⟩⟩
    · exact ⟨ra, rb, old⟩
    · exact False.elim (outside ra)
  · rintro ⟨ra, rb, old⟩
    exact ⟨ra, rb, Or.inl old⟩

theorem inside_remove_off_source (E : V → V → Prop) (region : V → Prop) (source target : V)
    (outside : ¬ region source) :
    inside (removeEdge E source target) region = inside E region := by
  funext a b
  apply propext
  constructor
  · rintro ⟨ra, rb, old, _⟩
    exact ⟨ra, rb, old⟩
  · rintro ⟨ra, rb, old⟩
    refine ⟨ra, rb, old, ?_⟩
    rintro ⟨rfl, _⟩
    exact outside ra
end LNF
