module

public import SccReach.Basic.SCC

/-! Edge-count extremes of loopless acyclic digraphs (R13b, COR-28): at most `n (n - 1) / 2` edges,
attained by the transitive tournament. -/

namespace SccReach

public section

open Classical

namespace Digraph

variable {n : Nat}

/-- Indicator of an edge. -/
@[expose] noncomputable def ind (G : Digraph n) (x y : Fin n) : Nat := if G.Edge x y then 1 else 0

theorem card_eq_sum (A : VSet n) :
    A.card = ((List.finRange n).map fun y => if y ∈ A then 1 else 0).sum := by
  unfold VSet.card
  generalize List.finRange n = l
  induction l with
  | nil => simp [VSet.cnt]
  | cons a l ih =>
    rw [VSet.cnt_cons, ih]
    simp [Nat.add_comm]

theorem edgeCount_eq_sum (G : Digraph n) :
    G.edgeCount = ((List.finRange n).map fun x => ((List.finRange n).map fun y => G.ind x y).sum).sum := by
  unfold edgeCount
  congr 1
  apply List.map_congr_left
  intro x _
  rw [card_eq_sum]
  rfl

theorem sum_comm (f : Fin n → Fin n → Nat) (l1 l2 : List (Fin n)) :
    (l1.map fun x => (l2.map fun y => f x y).sum).sum
      = (l2.map fun y => (l1.map fun x => f x y).sum).sum := by
  induction l1 generalizing l2 with
  | nil => induction l2 with
    | nil => simp
    | cons b l ih => simpa using ih
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    clear ih
    induction l2 with
    | nil => simp
    | cons b l2 ih2 =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih2]
      omega

theorem sum_add (f g : Fin n → Nat) (l : List (Fin n)) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_le (f g : Fin n → Nat) (l : List (Fin n)) (h : ∀ x, x ∈ l → f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

/-- Twice the edge count is the sum over ordered pairs of both directions. -/
theorem two_edgeCount (G : Digraph n) :
    2 * G.edgeCount = ((List.finRange n).map fun x =>
      ((List.finRange n).map fun y => G.ind x y + G.ind y x).sum).sum := by
  have h1 : ((List.finRange n).map fun x => ((List.finRange n).map fun y => G.ind x y + G.ind y x).sum)
      = (List.finRange n).map fun x => ((List.finRange n).map fun y => G.ind x y).sum
          + ((List.finRange n).map fun y => G.ind y x).sum := by
    apply List.map_congr_left
    intro x _
    exact sum_add (fun y => G.ind x y) (fun y => G.ind y x) _
  rw [h1, sum_add (fun x => ((List.finRange n).map fun y => G.ind x y).sum)
    (fun x => ((List.finRange n).map fun y => G.ind y x).sum), ← edgeCount_eq_sum,
    sum_comm (fun x y => G.ind y x)]
  rw [edgeCount_eq_sum]
  omega

theorem sum_const (l : List (Fin n)) (c : Nat) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; rw [Nat.succ_mul]; omega

theorem sum_ind_eq (x : Fin n) (l : List (Fin n)) (hnd : l.Nodup) (hx : x ∈ l) :
    (l.map fun y => if x = y then 1 else 0).sum = 1 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases h : x = a
    · subst h
      have : ∀ y ∈ l, ¬ x = y := fun y hy e => hnd.1 (e ▸ hy)
      have h0 : (l.map fun y => if x = y then 1 else 0).sum = 0 := by
        have : (l.map fun y => if x = y then 1 else 0) = l.map (fun _ => 0) :=
          List.map_congr_left fun y hy => by simp [this y hy]
        rw [this, sum_const]; simp
      simp [h0]
    · have hxl : x ∈ l := by
        rcases List.mem_cons.mp hx with e | e
        · exact absurd e h
        · exact e
      simp [h, ih hnd.2 hxl]

/-- The number of ordered pairs of distinct vertices. -/
theorem sum_offdiag :
    ((List.finRange n).map fun x => ((List.finRange n).map fun y => if x = y then 0 else 1).sum).sum
      = n * (n - 1) := by
  have h : ∀ x : Fin n, ((List.finRange n).map fun y => if x = y then 0 else 1).sum = n - 1 := by
    intro x
    have h1 : ((List.finRange n).map fun y => if x = y then 0 else 1).sum
        + ((List.finRange n).map fun y => if x = y then 1 else 0).sum = n := by
      rw [← sum_add]
      have : ∀ y : Fin n, ((if x = y then 0 else 1) + (if x = y then 1 else 0) : Nat) = 1 := by
        intro y; by_cases h : x = y <;> simp [h]
      simp [this, sum_const]
    have h2 : ((List.finRange n).map fun y => if x = y then 1 else 0).sum = 1 :=
      sum_ind_eq x _ (List.nodup_finRange n) (List.mem_finRange x)
    omega
  have : (List.finRange n).map (fun x => ((List.finRange n).map fun y => if x = y then 0 else 1).sum)
      = (List.finRange n).map (fun _ => n - 1) := List.map_congr_left fun x _ => h x
  rw [this, sum_const, List.length_finRange]

/-- COR-28: a loopless acyclic digraph has at most `n (n - 1) / 2` edges. -/
theorem dag_edgeCount_le (G : Digraph n) (h : ∀ v, ¬ G.Reaches v v) :
    2 * G.edgeCount ≤ n * (n - 1) := by
  rw [two_edgeCount, ← sum_offdiag]
  apply sum_le
  intro x _
  apply sum_le
  intro y _
  by_cases hxy : x = y
  · subst hxy
    have : ¬ G.Edge x x := fun e => h x (Reaches.edge e)
    simp [ind, this]
  · simp only [hxy, ite_false]
    unfold ind
    by_cases e1 : G.Edge x y
    · by_cases e2 : G.Edge y x
      · exact absurd ((Reaches.edge e1).trans (Reaches.edge e2)) (h x)
      · simp [e1, e2]
    · by_cases e2 : G.Edge y x <;> simp [e1, e2]

/-- The transitive tournament: an edge from every vertex to every larger one. -/
@[expose] def tournament (n : Nat) : Digraph n := fun x => VSet.ofPred fun y => x < y

theorem tournament_acyclic (n : Nat) : ∀ v, ¬ (tournament n).Reaches v v := by
  have key : ∀ x y : Fin n, (tournament n).Reaches x y → x < y := by
    intro x y p
    induction p with
    | edge e => exact e
    | tail _ e ih => exact Nat.lt_trans ih e
  intro v p
  exact Nat.lt_irrefl _ (key v v p)

theorem edge_tournament (n : Nat) (x y : Fin n) : (tournament n).Edge x y ↔ x < y := Iff.rfl

/-- The bound is attained by the transitive tournament. -/
theorem tournament_edgeCount (n : Nat) : 2 * (tournament n).edgeCount = n * (n - 1) := by
  rw [two_edgeCount, ← sum_offdiag]
  congr 1
  apply List.map_congr_left
  intro x _
  congr 1
  apply List.map_congr_left
  intro y _
  unfold ind
  simp only [edge_tournament]
  by_cases h1 : x < y
  · have : x ≠ y := Fin.ne_of_lt h1
    have h2 : ¬ y < x := Nat.not_lt.2 (Nat.le_of_lt h1)
    simp [h1, h2, this]
  · by_cases h2 : y < x
    · have : x ≠ y := fun e => by subst e; exact Nat.lt_irrefl _ h2
      simp [h1, h2, this]
    · have : x = y := Fin.ext (Nat.le_antisymm (Nat.not_lt.1 h2) (Nat.not_lt.1 h1))
      simp [h1, h2, this]

end Digraph

end

end SccReach
