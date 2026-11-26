module

public import LNF.Irreducible.ReducedHavlak

public section

/-! Cost of the reduced-Havlak view (`irred:inline:reduced_havlak_cost`): the preorder sort and the pass.

The order sort is an explicit counting merge sort (`msortC`), proved to return a sorted permutation with at
most `n·k` comparisons whenever `n ≤ 2^k` (`O(n log n)`).  Sorting the headers by their preorder number
puts every header parent before its child (the parent has the smaller preorder number), which is the
hypothesis of the pass (`ReducedHavlak.lean`); `reduced_havlak_total` combines the two: the sorted pass is
correct and costs `≤ n·k` comparisons plus `≤ 2n` finds, `≤ n` unions, and `≤ n` dominator-ancestry
queries.  The dominator-ancestry cost is therefore separately chargeable: one query per header whose parent
is an irreducible header, never more than `n`. -/

set_option autoImplicit false

namespace LNF.Irreducible

/-- Merge of two lists, counting key comparisons. -/
def mergeC {α : Type} (le : α → α → Bool) : List α → List α → List α × Nat
  | [], ys => (ys, 0)
  | x :: xs, [] => (x :: xs, 0)
  | x :: xs, y :: ys =>
    if le x y then
      let r := mergeC le xs (y :: ys)
      (x :: r.1, r.2 + 1)
    else
      let r := mergeC le (x :: xs) ys
      (y :: r.1, r.2 + 1)
termination_by xs ys => xs.length + ys.length

theorem mergeC_perm {α : Type} (le : α → α → Bool) :
    ∀ (xs ys : List α), ((mergeC le xs ys).1).Perm (xs ++ ys)
  | [], ys => by simp [mergeC]
  | x :: xs, [] => by simp [mergeC]
  | x :: xs, y :: ys => by
    unfold mergeC
    by_cases h : le x y = true
    · simp only [h, if_true]
      exact List.Perm.cons x (mergeC_perm le xs (y :: ys))
    · simp only [h, if_false]
      have := mergeC_perm le (x :: xs) ys
      exact (List.Perm.cons y this).trans List.perm_middle.symm
termination_by xs ys => xs.length + ys.length

theorem mergeC_cmp {α : Type} (le : α → α → Bool) :
    ∀ (xs ys : List α), (mergeC le xs ys).2 ≤ xs.length + ys.length
  | [], ys => by simp [mergeC]
  | x :: xs, [] => by simp [mergeC]
  | x :: xs, y :: ys => by
    unfold mergeC
    by_cases h : le x y = true
    · simp only [h, if_true]
      have := mergeC_cmp le xs (y :: ys)
      simp only [List.length_cons] at this ⊢
      omega
    · have h' : le x y = false := by simpa using h
      simp only [h', Bool.false_eq_true, ↓reduceIte]
      have := mergeC_cmp le (x :: xs) ys
      simp only [List.length_cons] at this ⊢
      omega
termination_by xs ys => xs.length + ys.length

/-- Sortedness for the key order `le`. -/
abbrev Sorted {α : Type} (le : α → α → Bool) (l : List α) : Prop :=
  l.Pairwise fun a b => le a b = true

theorem mergeC_sorted {α : Type} (le : α → α → Bool) (tr : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (tot : ∀ a b, le a b = true ∨ le b a = true) :
    ∀ (xs ys : List α), Sorted le xs → Sorted le ys → Sorted le (mergeC le xs ys).1
  | [], ys, _, hy => by simpa [mergeC] using hy
  | x :: xs, [], hx, _ => by simpa [mergeC] using hx
  | x :: xs, y :: ys, hx, hy => by
    unfold mergeC
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    by_cases h : le x y = true
    · simp only [h, if_true]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, mergeC_sorted le tr tot xs (y :: ys) hx'.2 hy⟩
      have hz' := (mergeC_perm le xs (y :: ys)).mem_iff.mp hz
      rcases List.mem_append.mp hz' with h1 | h1
      · exact hx'.1 z h1
      · rcases List.mem_cons.mp h1 with e | h2
        · rw [e]; exact h
        · exact tr _ _ _ h (hy'.1 z h2)
    · simp only [h, if_false]
      have hyx : le y x = true := (tot x y).resolve_left h
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, mergeC_sorted le tr tot (x :: xs) ys hx hy'.2⟩
      have hz' := (mergeC_perm le (x :: xs) ys).mem_iff.mp hz
      rcases List.mem_append.mp hz' with h1 | h1
      · rcases List.mem_cons.mp h1 with e | h2
        · rw [e]; exact hyx
        · exact tr _ _ _ hyx (hx'.1 z h2)
      · exact hy'.1 z h1
termination_by xs ys => xs.length + ys.length

/-- Merge sort, counting comparisons. -/
def msortC {α : Type} (le : α → α → Bool) (l : List α) : List α × Nat :=
  if h : l.length ≤ 1 then (l, 0) else
    let a := msortC le (l.take (l.length / 2))
    let b := msortC le (l.drop (l.length / 2))
    let m := mergeC le a.1 b.1
    (m.1, a.2 + b.2 + m.2)
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

theorem msortC_perm {α : Type} (le : α → α → Bool) (l : List α) :
    ((msortC le l).1).Perm l := by
  unfold msortC
  by_cases h : l.length ≤ 1
  · simp [h]
  · simp only [h, dite_false]
    have h1 := msortC_perm le (l.take (l.length / 2))
    have h2 := msortC_perm le (l.drop (l.length / 2))
    have hm := mergeC_perm le (msortC le (l.take (l.length / 2))).1 (msortC le (l.drop (l.length / 2))).1
    refine hm.trans ((List.Perm.append h1 h2).trans ?_)
    rw [List.take_append_drop]
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

theorem msortC_sorted {α : Type} (le : α → α → Bool)
    (tr : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (tot : ∀ a b, le a b = true ∨ le b a = true) (l : List α) :
    Sorted le (msortC le l).1 := by
  unfold msortC
  by_cases h : l.length ≤ 1
  · simp only [h, dite_true]
    match l, h with
    | [], _ => exact List.Pairwise.nil
    | [a], _ => exact List.pairwise_singleton _ _
  · simp only [h, dite_false]
    exact mergeC_sorted le tr tot _ _ (msortC_sorted le tr tot (l.take (l.length / 2)))
      (msortC_sorted le tr tot (l.drop (l.length / 2)))
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

/-- **`O(n log n)` comparisons**: at most `n·k` whenever `n ≤ 2^k`. -/
theorem msortC_cmp {α : Type} (le : α → α → Bool) :
    ∀ (k : Nat) (l : List α), l.length ≤ 2 ^ k → (msortC le l).2 ≤ l.length * k := by
  intro k
  induction k with
  | zero =>
    intro l hl
    unfold msortC
    have : l.length ≤ 1 := by simpa using hl
    simp [this]
  | succ k ih =>
    intro l hl
    unfold msortC
    by_cases h : l.length ≤ 1
    · simp [h]
    · simp only [h, dite_false]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have ha := ih (l.take (l.length / 2)) (by simp only [List.length_take]; omega)
      have hb := ih (l.drop (l.length / 2)) (by simp only [List.length_drop]; omega)
      have hm := mergeC_cmp le (msortC le (l.take (l.length / 2))).1 (msortC le (l.drop (l.length / 2))).1
      have pa := (msortC_perm le (l.take (l.length / 2))).length_eq
      have pb := (msortC_perm le (l.drop (l.length / 2))).length_eq
      simp only [List.length_take, List.length_drop] at ha hb pa pb
      have e1 : min (l.length / 2) l.length * k + (l.length - l.length / 2) * k = l.length * k := by
        rw [← Nat.add_mul]
        congr 1
        omega
      show (msortC le (l.take (l.length / 2))).2 + (msortC le (l.drop (l.length / 2))).2 +
        (mergeC le (msortC le (l.take (l.length / 2))).1 (msortC le (l.drop (l.length / 2))).1).2 ≤
        l.length * (k + 1)
      have e2 : l.length * (k + 1) = l.length * k + l.length := by rw [Nat.mul_succ]
      omega

/-- **The sorted pass.**  Let the headers `vs` be distinct, each header parent a listed header with a
smaller preorder number.  Sorting by preorder number (`msortC`, `≤ n·k` comparisons for `n ≤ 2^k`) gives
an order on which the pass is correct (`RHInv`: the roots, reduced parents and cluster lists are the
specified ones), with `≤ 2n` finds, `≤ n` unions, `≤ n` dominator-ancestry queries and `≤ n`
entry-intersection tests. -/
theorem reduced_havlak_total (I : RHInput) (pre : Nat → Nat) (vs : List Nat) (hnd : vs.Nodup)
    (hpar : ∀ x ∈ vs, I.H x ≠ 0 → I.H x ∈ vs ∧ pre (I.H x) < pre x) (k : Nat)
    (hk : vs.length ≤ 2 ^ k) :
    let order := (msortC (fun a b => decide (pre a ≤ pre b)) vs).1
    RHInv I order (rhPass I order) ∧
    (msortC (fun a b => decide (pre a ≤ pre b)) vs).2 ≤ vs.length * k ∧
    (rhPass I order).finds ≤ 2 * vs.length ∧ (rhPass I order).unions ≤ vs.length ∧
    (rhPass I order).queries ≤ vs.length ∧ (rhPass I order).tests ≤ vs.length := by
  intro order
  have perm : order.Perm vs := msortC_perm (fun a b => decide (pre a ≤ pre b)) vs
  have srt : Sorted (fun a b => decide (pre a ≤ pre b)) order := msortC_sorted (fun a b => decide (pre a ≤ pre b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [decide_eq_true_eq]; omega) vs
  have hlen : order.length = vs.length := perm.length_eq
  have hnd' : order.Nodup := perm.nodup_iff.mpr hnd
  have hcl : ∀ d x t, order = d ++ x :: t → I.H x ≠ 0 → I.H x ∈ d := by
    intro d x t e hH
    have hxv : x ∈ vs := perm.mem_iff.mp (by rw [e]; simp)
    obtain ⟨hHv, hlt⟩ := hpar x hxv hH
    have hHo : I.H x ∈ order := perm.mem_iff.mpr hHv
    rw [e] at hHo srt
    rcases List.mem_append.mp hHo with h1 | h1
    · exact h1
    · exfalso
      rcases List.mem_cons.mp h1 with h2 | h2
      · rw [h2] at hlt; omega
      · have := (List.pairwise_append.mp srt).2.1
        have hxx := List.rel_of_pairwise_cons (List.pairwise_append.mp srt).2.1 h2
        simp only [decide_eq_true_eq] at hxx
        omega
  have inv := rhPass_inv I order hnd' hcl
  have cost := rhPass_cost I order hnd' hcl
  have cmp := msortC_cmp (fun a b => decide (pre a ≤ pre b)) k vs hk
  refine ⟨inv, cmp, ?_, ?_, ?_, ?_⟩
  · rw [← hlen]; exact cost.1
  · rw [← hlen]; exact cost.2.1
  · rw [← hlen]; exact cost.2.2.1
  · rw [← hlen]; exact cost.2.2.2

end LNF.Irreducible
