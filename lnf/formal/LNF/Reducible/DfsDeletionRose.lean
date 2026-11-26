module

/-! Generic rose trees and their Euler tours (no dependency on the deletion model).  Used to read off
    the oracle walk's tree: a subtree's tour is an infix of the whole tour, so in a duplicate-free tour
    a parent's entry precedes its children's events and its exit follows them, and earlier siblings
    finish before later ones start. -/


public section
set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u}

inductive RT (W : Type u) where
  | node : W → List (RT W) → RT W

@[expose] def RT.lab : RT W → W
  | .node v _ => v

@[expose] def RT.kids : RT W → List (RT W)
  | .node _ ks => ks

mutual
@[expose] def RT.euler : RT W → List (W × Bool)
  | .node v ks => (v, false) :: (RT.eulerL ks ++ [(v, true)])
@[expose] def RT.eulerL : List (RT W) → List (W × Bool)
  | [] => []
  | t :: ts => RT.euler t ++ RT.eulerL ts
end

theorem RT.euler_node (v : W) (ks : List (RT W)) :
    (RT.node v ks).euler = (v, false) :: (RT.eulerL ks ++ [(v, true)]) := by
  simp [RT.euler]

theorem RT.eulerL_nil : RT.eulerL ([] : List (RT W)) = [] := by simp [RT.eulerL]

theorem RT.eulerL_cons (t : RT W) (ts : List (RT W)) : RT.eulerL (t :: ts) = t.euler ++ RT.eulerL ts := by
  simp [RT.eulerL]

theorem RT.eulerL_append : ∀ (a b : List (RT W)), RT.eulerL (a ++ b) = RT.eulerL a ++ RT.eulerL b
  | [], b => by simp [RT.eulerL_nil]
  | t :: a, b => by
    rw [List.cons_append, RT.eulerL_cons, RT.eulerL_cons, RT.eulerL_append a b, List.append_assoc]

theorem RT.euler_lab (t : RT W) : ∃ body, t.euler = (t.lab, false) :: (body ++ [(t.lab, true)]) := by
  cases t with
  | node v ks => exact ⟨RT.eulerL ks, by rw [RT.euler_node]; rfl⟩

/-- a member's tour is an infix of the list's tour -/
theorem RT.eulerL_mem (k : RT W) : ∀ (ks : List (RT W)), k ∈ ks →
    ∃ X Y, RT.eulerL ks = X ++ k.euler ++ Y := by
  intro ks
  induction ks with
  | nil => intro h; exact absurd h (by simp)
  | cons t ts ih =>
    intro h
    rw [RT.eulerL_cons]
    rcases List.mem_cons.mp h with e | e
    · subst e; exact ⟨[], RT.eulerL ts, by simp⟩
    · obtain ⟨X, Y, hXY⟩ := ih e
      exact ⟨t.euler ++ X, Y, by rw [hXY]; simp [List.append_assoc]⟩

/-- two members in order: the first one's tour precedes the second one's -/
theorem RT.eulerL_two (k1 k2 : RT W) : ∀ (ks : List (RT W)), ks.Pairwise (fun a b => True) →
    (∃ X Y, ks = X ++ k1 :: Y ∧ k2 ∈ Y) →
    ∃ X Y Z, RT.eulerL ks = X ++ k1.euler ++ Y ++ k2.euler ++ Z := by
  intro ks _ h
  obtain ⟨X, Y, rfl, hk2⟩ := h
  obtain ⟨Y1, Y2, hY⟩ := RT.eulerL_mem k2 Y hk2
  refine ⟨RT.eulerL X, Y1, Y2, ?_⟩
  rw [RT.eulerL_append, RT.eulerL_cons, hY]
  simp [List.append_assoc]

/-- `s` is a subtree of `t` -/
inductive RT.Sub : RT W → RT W → Prop
  | refl (t : RT W) : RT.Sub t t
  | child (s : RT W) (v : W) (ks : List (RT W)) (k : RT W) : k ∈ ks → RT.Sub s k → RT.Sub s (.node v ks)

theorem RT.sub_infix {s t : RT W} (h : RT.Sub s t) : ∃ A B, t.euler = A ++ s.euler ++ B := by
  induction h with
  | refl => exact ⟨[], [], by simp⟩
  | child v ks k hk _ ih =>
    obtain ⟨A, B, hAB⟩ := ih
    obtain ⟨X, Y, hXY⟩ := RT.eulerL_mem k ks hk
    refine ⟨(v, false) :: (X ++ A), B ++ (Y ++ [(v, true)]), ?_⟩
    rw [RT.euler_node, hXY, hAB]
    simp [List.append_assoc]

theorem RT.sub_trans {r s t : RT W} (h1 : RT.Sub r s) (h2 : RT.Sub s t) : RT.Sub r t := by
  induction h2 with
  | refl => exact h1
  | child v ks k hk _ ih => exact RT.Sub.child r v ks k hk ih

/-! Positions in a duplicate-free list. -/

theorem idxOf_mid {α : Type _} [DecidableEq α] (x : α) : ∀ (A B : List α), x ∉ A →
    (A ++ x :: B).idxOf x = A.length := by
  intro A
  induction A with
  | nil => intro B _; simp [List.idxOf_cons_self]
  | cons a A ih =>
    intro B h
    have hax : a ≠ x := fun e => h (e ▸ List.mem_cons_self)
    have hA : x ∉ A := fun m => h (List.mem_cons_of_mem _ m)
    rw [List.cons_append]
    simp [List.idxOf_cons, hax, ih B hA]

/-- in a duplicate-free list, an element occurring before another has the smaller index -/
theorem idxOf_lt_of_split {α : Type _} [DecidableEq α] (l : List α) (hl : l.Nodup) (x y : α)
    (P Q : List α) (hs : l = P ++ x :: Q) (hy : y ∈ Q) : l.idxOf x < l.idxOf y := by
  subst hs
  have hxP : x ∉ P := by
    intro m
    have := (List.nodup_append.mp hl).2.2 x m x List.mem_cons_self
    exact this rfl
  rw [idxOf_mid x P Q hxP]
  obtain ⟨Q1, Q2, rfl⟩ := List.append_of_mem hy
  have hyP : y ∉ P := by
    intro m
    exact (List.nodup_append.mp hl).2.2 y m y (by simp) rfl
  have hyx : y ∉ x :: Q1 := by
    intro m
    have hl2 := (List.nodup_append.mp hl).2.1
    rw [show x :: (Q1 ++ y :: Q2) = (x :: Q1) ++ y :: Q2 by rfl] at hl2
    exact (List.nodup_append.mp hl2).2.2 y m y List.mem_cons_self rfl
  have hyPx : y ∉ P ++ x :: Q1 := by
    intro m
    rcases List.mem_append.mp m with m | m
    · exact hyP m
    · exact hyx m
  rw [show P ++ x :: (Q1 ++ y :: Q2) = (P ++ x :: Q1) ++ y :: Q2 by simp, idxOf_mid y _ Q2 hyPx]
  simp

end LNF.Reducible.DfsDel
