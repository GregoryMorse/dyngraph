module

public import LNF.JungleIntervals

public section

/-! A DFS interval tree from local data: every parent interval contains its children,
    siblings are disjoint, stamps are injective.  Laminarity and the no-gap parent property
    are DERIVED (ancestor-child decomposition), not assumed.  Shared by the insertion and
    deletion backends. -/

set_option autoImplicit false

namespace LNF

open ReducibleFlow.Formal

universe u
variable {V : Type u}

structure StructuredTree (V : Type u) where
  parent : V → Option V
  pre : Option V → Nat
  post : Option V → Nat
  interval_valid : ∀ v, pre v < post v
  pre_injective : ∀ a b, pre a = pre b → a = b
  post_injective : ∀ a b, post a = post b → a = b
  events_distinct : ∀ a b, pre a ≠ post b
  parent_strict : ∀ v, pre (parent v) < pre (some v)
  parent_inside : ∀ v, pre (parent v) ≤ pre (some v) ∧ post (some v) ≤ post (parent v)
  root_inside : ∀ v, pre none ≤ pre (some v) ∧ post (some v) ≤ post none
  sibling_disjoint : ∀ v w, v ≠ w → parent v = parent w →
    post (some v) < pre (some w) ∨ post (some w) < pre (some v)

namespace StructuredTree

variable (T : StructuredTree V)

theorem contains_of_reach {a b : Option V} (walk : Reach (parentEdge T.parent) a b) :
    T.pre a ≤ T.pre b ∧ T.post b ≤ T.post a := by
  induction walk with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @tail m t _ edge ih =>
    obtain ⟨v, rfl, par⟩ := edge
    have inc := T.parent_inside v
    rw [par] at inc
    exact ⟨Nat.le_trans ih.1 inc.1, Nat.le_trans inc.2 ih.2⟩

theorem root_reach (v : V) : Reach (parentEdge T.parent) none (some v) := by
  induction h : T.pre (some v) using Nat.strongRecOn generalizing v with
  | _ n ih =>
    cases hp : T.parent v with
    | none => exact Reach.tail Reach.refl ⟨v, rfl, hp⟩
    | some q =>
      have lt := T.parent_strict v
      rw [hp] at lt
      exact Reach.tail (ih (T.pre (some q)) (by omega) q rfl) ⟨v, rfl, hp⟩

theorem child_of_reach {d a : Option V} (walk : Reach (parentEdge T.parent) d a) (ne : a ≠ d) :
    ∃ e, T.parent e = d ∧ Reach (parentEdge T.parent) (some e) a := by
  induction walk with
  | refl => exact absurd rfl ne
  | @tail m t _ edge ih =>
    obtain ⟨v, rfl, par⟩ := edge
    by_cases hm : m = d
    · subst hm; exact ⟨v, par, Reach.refl⟩
    · obtain ⟨e, he, hr⟩ := ih hm
      exact ⟨e, he, Reach.tail hr ⟨v, rfl, par⟩⟩

/-- tree-disjointness: any two vertices are ancestor-related or have disjoint intervals -/
theorem tree_cases : ∀ (n : Nat) (a b : Option V), T.pre a + T.pre b ≤ n →
    Reach (parentEdge T.parent) a b ∨ Reach (parentEdge T.parent) b a ∨
      T.post a < T.pre b ∨ T.post b < T.pre a := by
  intro n
  induction n with
  | zero =>
    intro a b h
    -- both pre = 0 forces a = b
    have : T.pre a = T.pre b := by omega
    have := T.pre_injective _ _ this
    subst this
    exact Or.inl Reach.refl
  | succ n ih =>
    intro a b h
    cases a with
    | none => exact Or.inl (by
        cases b with
        | none => exact Reach.refl
        | some w => exact T.root_reach w)
    | some v =>
      cases b with
      | none => exact Or.inr (Or.inl (T.root_reach v))
      | some w =>
        by_cases hvw : v = w
        · subst hvw; exact Or.inl Reach.refl
        · -- compare pre
          by_cases lt : T.pre (some v) < T.pre (some w)
          · -- w deeper: use parent d of w
            have hd := T.parent_strict w
            have hin := T.parent_inside w
            have hvalid := T.interval_valid (some v)
            have hvalidw := T.interval_valid (some w)
            have ihd := ih (some v) (T.parent w) (by omega)
            rcases ihd with r1 | r2 | r3 | r4
            · exact Or.inl (Reach.tail r1 ⟨w, rfl, rfl⟩)
            · by_cases hav : some v = T.parent w
              · exact Or.inl (hav ▸ Reach.tail Reach.refl ⟨w, rfl, rfl⟩)
              · obtain ⟨e, he, hr⟩ := T.child_of_reach r2 (fun h => hav h)
                by_cases hew : e = w
                · subst hew; exact Or.inr (Or.inl hr)
                · have sd := T.sibling_disjoint e w hew (by rw [he])
                  have hc := T.contains_of_reach hr
                  right; right
                  rcases sd with s | s
                  · left; omega
                  · right; omega
            · right; right; left; omega
            · right; right; right; omega
          · -- v deeper: symmetric, use parent c of v
            have hlt : T.pre (some w) < T.pre (some v) := by
              refine Nat.lt_of_le_of_ne (by omega) (fun e => hvw (by
                have := T.pre_injective _ _ e
                exact (Option.some.inj this).symm))
            have hd := T.parent_strict v
            have hin := T.parent_inside v
            have hvalid := T.interval_valid (some v)
            have hvalidw := T.interval_valid (some w)
            have ihd := ih (T.parent v) (some w) (by omega)
            rcases ihd with r1 | r2 | r3 | r4
            · by_cases hav : some w = T.parent v
              · exact Or.inr (Or.inl (hav ▸ Reach.tail Reach.refl ⟨v, rfl, rfl⟩))
              · obtain ⟨e, he, hr⟩ := T.child_of_reach r1 (fun h => hav h)
                by_cases hev : e = v
                · subst hev; exact Or.inl hr
                · have sd := T.sibling_disjoint e v hev (by rw [he])
                  have hc := T.contains_of_reach hr
                  right; right
                  rcases sd with s | s
                  · right; omega
                  · left; omega
            · exact Or.inr (Or.inl (Reach.tail r2 ⟨v, rfl, rfl⟩))
            · right; right; left; omega
            · right; right; right; omega

theorem laminar (a b : Option V) :
    (T.pre a ≤ T.pre b ∧ T.post b ≤ T.post a) ∨ (T.pre b ≤ T.pre a ∧ T.post a ≤ T.post b) ∨
      T.post a < T.pre b ∨ T.post b < T.pre a := by
  rcases T.tree_cases _ a b (Nat.le_refl _) with r | r | r | r
  · exact Or.inl (T.contains_of_reach r)
  · exact Or.inr (Or.inl (T.contains_of_reach r))
  · exact Or.inr (Or.inr (Or.inl r))
  · exact Or.inr (Or.inr (Or.inr r))

theorem parent_cover (a b : Option V) (ne : a ≠ b) (inside : T.pre a ≤ T.pre b ∧ T.post b ≤ T.post a) :
    ∃ v, b = some v ∧ T.pre a ≤ T.pre (T.parent v) ∧ T.post (T.parent v) ≤ T.post a := by
  have va := T.interval_valid a
  have vb := T.interval_valid b
  rcases T.tree_cases _ a b (Nat.le_refl _) with r | r | r | r
  · cases r with
    | refl => exact absurd rfl ne
    | tail walk edge =>
      obtain ⟨v, rfl, par⟩ := edge
      have c := T.contains_of_reach walk
      subst par
      exact ⟨v, rfl, c.1, c.2⟩
  · have c := T.contains_of_reach r
    exact absurd (T.pre_injective _ _ (by omega)) ne
  · omega
  · omega

@[expose] def toIntervalTreeData : IntervalTreeData V where
  parent := T.parent
  pre := T.pre
  post := T.post
  interval_valid := T.interval_valid
  pre_injective := T.pre_injective
  post_injective := T.post_injective
  interval_laminar := T.laminar
  events_distinct := T.events_distinct
  parent_strict := T.parent_strict
  parent_inside := T.parent_inside
  root_inside := T.root_inside
  parent_cover := T.parent_cover

/-- the resulting jungle -/
@[expose] def toJungle : Jungle V := T.toIntervalTreeData.toJungle

end StructuredTree

end LNF
