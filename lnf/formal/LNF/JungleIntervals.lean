module

public import LNF.Jungle

public section

/-! Construct a real jungle from arithmetic interval/parent data. The
ancestry and spanning conclusions are derived by well-founded parent
recursion. The input checks do not assume any reachability conclusion. -/

set_option autoImplicit false
namespace LNF
open ReducibleFlow.Formal
universe u
variable {V : Type u}

structure IntervalTreeData (V : Type u) where
  parent : V → Option V
  pre : Option V → Nat
  post : Option V → Nat
  interval_valid : ∀ v, pre v < post v
  pre_injective : ∀ a b, pre a = pre b → a = b
  post_injective : ∀ a b, post a = post b → a = b
  interval_laminar : ∀ a b,
    (pre a ≤ pre b ∧ post b ≤ post a) ∨
    (pre b ≤ pre a ∧ post a ≤ post b) ∨ post a < pre b ∨ post b < pre a
  events_distinct : ∀ a b, pre a ≠ post b
  parent_strict : ∀ v, pre (parent v) < pre (some v)
  parent_inside : ∀ v, pre (parent v) ≤ pre (some v) ∧ post (some v) ≤ post (parent v)
  root_inside : ∀ v, pre none ≤ pre (some v) ∧ post (some v) ≤ post none
  parent_cover : ∀ a b, a ≠ b → pre a ≤ pre b ∧ post b ≤ post a →
    ∃ v, b = some v ∧ pre a ≤ pre (parent v) ∧ post (parent v) ≤ post a

@[expose] def IntervalTreeData.Contains (data : IntervalTreeData V) (a b : Option V) : Prop :=
  data.pre a ≤ data.pre b ∧ data.post b ≤ data.post a

theorem IntervalTreeData.contains_of_reach (data : IntervalTreeData V) {a b : Option V}
    (walk : Reach (parentEdge data.parent) a b) : data.Contains a b := by
  induction walk with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @tail middle target _ edge ih =>
    obtain ⟨v, rfl, parent⟩ := edge
    have included := data.parent_inside v
    rw [parent] at included
    exact ⟨Nat.le_trans ih.1 included.1, Nat.le_trans included.2 ih.2⟩

/-- Interval containment reaches the target's parent until its source is met. -/
theorem IntervalTreeData.reach_of_contains (data : IntervalTreeData V) (a b : Option V)
    (inside : data.Contains a b) : Reach (parentEdge data.parent) a b := by
  classical
  by_cases same : a = b
  · subst b
    exact Reach.refl
  · obtain ⟨v, target, before⟩ := data.parent_cover a b same inside
    rw [target]
    exact Reach.tail (data.reach_of_contains a (data.parent v) before) ⟨v, rfl, rfl⟩
termination_by data.pre b
decreasing_by simpa only [target] using data.parent_strict v

@[expose] def IntervalTreeData.toJungle (data : IntervalTreeData V) : Jungle V where
  parent := data.parent
  pre := data.pre
  post := data.post
  interval_valid := data.interval_valid
  pre_injective := data.pre_injective
  post_injective := data.post_injective
  interval_laminar := data.interval_laminar
  events_distinct := data.events_distinct
  parent_strict := data.parent_strict
  spans := fun v => data.reach_of_contains none (some v) (data.root_inside v)
  ancestry_intervals := fun a b => ⟨data.contains_of_reach, data.reach_of_contains a b⟩

end LNF
