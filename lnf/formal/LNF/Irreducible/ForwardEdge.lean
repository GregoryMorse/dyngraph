module

public import LNF.Irreducible.LocalizationStatements

public section

/-! Forward-edge exactness (`irred:thm:forward`, parts (i)--(ii)) for insertion and deletion.

For a forward edge `(x,y)` of the jungle (`x` a proper ancestor of `y`) the tree path from `x`
to `y` stays inside every region `T(h)` containing `x`, so the edge never changes reachability
inside any region: bodies are unchanged.  Records change exactly at the stages containing `y`
in their body whose subtree excludes `x`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The tree path from `x` to a descendant `y` stays inside `T(h)` when `x ∈ T(h)`. -/
theorem tree_walk_inside (C : NConf Nat) {h x y : Nat}
    (hx : C.jungle.Anc h x) (xy : C.jungle.Anc x y) :
    Reach (inside C.edge (C.jungle.Anc h)) x y := by
  induction xy with
  | refl => exact Reach.refl
  | @tail b c _ e ih =>
    have hb : C.jungle.Anc h b := ancestor_trans' hx ‹C.jungle.Anc x b›
    have hc : C.jungle.Anc h c := Reach.tail hb e
    exact Reach.tail ih ⟨hb, hc, C.real_tree_edges b c e⟩

theorem forward_insert_reach (C : NConf Nat) {x y h : Nat}
    (fwd : C.jungle.Anc x y) (a b : Nat) :
    Reach (inside (insertEdge C.edge x y) (C.jungle.Anc h)) a b ↔
      Reach (inside C.edge (C.jungle.Anc h)) a b := by
  constructor
  · refine reach_simulate (fun p q ⟨pp, pq, e⟩ => ?_)
    rcases e with e | ⟨rfl, rfl⟩
    · exact Reach.tail Reach.refl ⟨pp, pq, e⟩
    · exact tree_walk_inside C pp fwd
  · exact reach_mono (fun p q ⟨pp, pq, e⟩ => ⟨pp, pq, Or.inl e⟩)

theorem tree_walk_avoiding (C : NConf Nat) {h x y a z : Nat}
    (nontree : C.jungle.parent y ≠ some x)
    (ha : C.jungle.Anc h a) (az : C.jungle.Anc a z) :
    Reach (inside (removeEdge C.edge x y) (C.jungle.Anc h)) a z := by
  induction az with
  | refl => exact Reach.refl
  | @tail b c _ e ih =>
    have hb : C.jungle.Anc h b := ancestor_trans' ha ‹C.jungle.Anc a b›
    have hc : C.jungle.Anc h c := Reach.tail hb e
    refine Reach.tail ih ⟨hb, hc, C.real_tree_edges b c e, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact nontree e

theorem forward_remove_reach (C : NConf Nat) {x y h : Nat}
    (nontree : C.jungle.parent y ≠ some x) (fwd : C.jungle.Anc x y) (a b : Nat) :
    Reach (inside (removeEdge C.edge x y) (C.jungle.Anc h)) a b ↔
      Reach (inside C.edge (C.jungle.Anc h)) a b := by
  constructor
  · exact reach_mono (fun p q ⟨pp, pq, e⟩ => ⟨pp, pq, e.1⟩)
  · refine reach_simulate (fun p q ⟨pp, pq, e⟩ => ?_)
    by_cases s : p = x ∧ q = y
    · obtain ⟨rfl, rfl⟩ := s
      exact tree_walk_avoiding C nontree pp fwd
    · exact Reach.tail Reach.refl ⟨pp, pq, e, s⟩

/-- Forward-edge insertion: bodies are unchanged and the record delta is exactly `(x,y)` at the
stages whose region excludes `x` and whose body contains `y` strictly. -/
theorem forward_insert_exact (C : NConf Nat) (x y h : Nat)
    (fwd : C.jungle.Anc x y) :
    let P := C.jungle.Anc h
    (∀ w, LocalBody (insertEdge C.edge x y) P h w ↔ LocalBody C.edge P h w) ∧
    (∀ w u, Records (insertEdge C.edge x y) P h w u ↔
      Records C.edge P h w u ∨
        (LocalBody C.edge P h y ∧ y ≠ h ∧ ¬ P x ∧ w = x ∧ u = y)) ∧
    ((∃ w u, Records (insertEdge C.edge x y) P h w u) ↔
      (∃ w u, Records C.edge P h w u) ∨ (LocalBody C.edge P h y ∧ y ≠ h ∧ ¬ P x)) := by
  intro P
  have body : ∀ w, LocalBody (insertEdge C.edge x y) P h w ↔ LocalBody C.edge P h w := fun w => by
    unfold LocalBody
    rw [forward_insert_reach C fwd]
  have rcd : ∀ w u, Records (insertEdge C.edge x y) P h w u ↔
      Records C.edge P h w u ∨ (LocalBody C.edge P h y ∧ y ≠ h ∧ ¬ P x ∧ w = x ∧ u = y) := by
    intro w u
    unfold Records
    rw [body u]
    constructor
    · rintro ⟨lb, une, e | ⟨rfl, rfl⟩, pw⟩
      · exact Or.inl ⟨lb, une, e, pw⟩
      · exact Or.inr ⟨lb, une, pw, rfl, rfl⟩
    · rintro (⟨lb, une, e, pw⟩ | ⟨lb, une, pw, rfl, rfl⟩)
      · exact ⟨lb, une, Or.inl e, pw⟩
      · exact ⟨lb, une, Or.inr ⟨rfl, rfl⟩, pw⟩
  refine ⟨body, rcd, ?_⟩
  constructor
  · rintro ⟨w, u, r⟩
    rcases (rcd w u).mp r with r | ⟨a, b, c, _⟩
    · exact Or.inl ⟨w, u, r⟩
    · exact Or.inr ⟨a, b, c⟩
  · rintro (⟨w, u, r⟩ | ⟨a, b, c⟩)
    · exact ⟨w, u, (rcd w u).mpr (Or.inl r)⟩
    · exact ⟨x, y, (rcd x y).mpr (Or.inr ⟨a, b, c, rfl, rfl⟩)⟩

/-- Forward-edge deletion (the edge is not a tree edge): bodies are unchanged and exactly the
pair `(x,y)` leaves the records of the stages excluding `x` whose body contains `y`. -/
theorem forward_delete_exact (C : NConf Nat) (x y h : Nat)
    (fwd : C.jungle.Anc x y) (nontree : C.jungle.parent y ≠ some x) :
    let P := C.jungle.Anc h
    (∀ w, LocalBody (removeEdge C.edge x y) P h w ↔ LocalBody C.edge P h w) ∧
    (∀ w u, Records (removeEdge C.edge x y) P h w u ↔
      Records C.edge P h w u ∧ ¬ (w = x ∧ u = y)) := by
  intro P
  have body : ∀ w, LocalBody (removeEdge C.edge x y) P h w ↔ LocalBody C.edge P h w := fun w => by
    unfold LocalBody
    rw [forward_remove_reach C nontree fwd]
  refine ⟨body, fun w u => ?_⟩
  unfold Records
  rw [body u]
  constructor
  · rintro ⟨lb, une, ⟨e, ne⟩, pw⟩
    exact ⟨⟨lb, une, e, pw⟩, ne⟩
  · rintro ⟨⟨lb, une, e, pw⟩, ne⟩
    exact ⟨lb, une, ⟨e, ne⟩, pw⟩

/-- The set of stages whose region excludes `x` is closed downward along a header chain:
if `x ∉ T(h₂)` for an outer stage `h₂` then `x ∉ T(h₁)` for every inner stage `h₁`. -/
theorem excluded_prefix (J : NJungle Nat) {x h₁ h₂ : Nat} (inner : J.Anc h₂ h₁)
    (out : ¬ J.Anc h₂ x) : ¬ J.Anc h₁ x :=
  fun a => out (ancestor_trans' inner a)

/-- No-op corollary (`cor:noop`): an edge `(x,y)` that is neither a back nor a self edge
(`x ∉ T(y)`) whose target lies in no stage's body (`H[y] = none`) changes no body and no record,
on insertion and on deletion alike. -/
theorem noop_update (J : NJungle Nat) (E : Nat → Nat → Prop) (x y : Nat)
    (nb : ¬ J.Anc y x)
    (hnone : ∀ h, h ≠ y → ¬ LocalBody E (J.Anc h) h y) (h : Nat) :
    (∀ w, LocalBody (insertEdge E x y) (J.Anc h) h w ↔ LocalBody E (J.Anc h) h w) ∧
    (∀ w, LocalBody (removeEdge E x y) (J.Anc h) h w ↔ LocalBody E (J.Anc h) h w) ∧
    (∀ w u, Records (insertEdge E x y) (J.Anc h) h w u ↔ Records E (J.Anc h) h w u) ∧
    (∀ w u, Records (removeEdge E x y) (J.Anc h) h w u ↔ Records E (J.Anc h) h w u) := by
  by_cases hy : h = y
  · subst hy
    have bi : ∀ w, LocalBody (insertEdge E x h) (J.Anc h) h w ↔ LocalBody E (J.Anc h) h w :=
      fun w => insert_body_unchanged (Or.inl nb)
    have bd : ∀ w, LocalBody (removeEdge E x h) (J.Anc h) h w ↔ LocalBody E (J.Anc h) h w :=
      fun w => delete_body_unchanged (Or.inl nb)
    refine ⟨bi, bd, fun w u => ?_, fun w u => ?_⟩
    · constructor
      · rintro ⟨lb, une, e | ⟨_, rfl⟩, pw⟩
        · exact ⟨(bi u).mp lb, une, e, pw⟩
        · exact absurd rfl une
      · exact fun r => records_insert_mono r
    · constructor
      · rintro ⟨lb, une, ⟨e, _⟩, pw⟩
        exact ⟨(bd u).mp lb, une, e, pw⟩
      · rintro ⟨lb, une, e, pw⟩
        exact ⟨(bd u).mpr lb, une, ⟨e, fun ⟨_, c⟩ => une c⟩, pw⟩
  · have c := hnone h hy
    exact ⟨fun w => insert_body_unchanged (Or.inr c), fun w => delete_body_unchanged (Or.inr c),
      fun w u => records_insert_unchanged c, fun w u => records_remove_unchanged c⟩

end LNF.Irreducible
