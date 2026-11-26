module

public import LNF.Irreducible.RescanRecords

public section

/-! Size of the rescan family (`irred:prop:rescan`): `n = p + q + 4` vertices and `m` edges with
`max(p, q) ≤ m ≤ 2q + p + 5`, so `n + m = Θ(p + q)`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem countP_or_le {α : Type} (L : List α) (f g : α → Bool) :
    L.countP (fun x => f x || g x) ≤ L.countP f + L.countP g := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.countP_cons]
    cases f a <;> cases g a <;> simp <;> omega

theorem cnt_pt (c : Nat) : ∀ N, (List.range N).countP (fun x => decide (x = c)) ≤ 1 := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append]
    simp only [List.countP_cons, List.countP_nil]
    by_cases h : N = c
    · subst h
      have : (List.range N).countP (fun x => decide (x = N)) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha; have := List.mem_range.mp ha; simp; omega
      simp [this]
    · simp [h]; exact ih

section
variable (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q)

open Classical in
include hP hQ in
theorem rf_edgeCount_le (ins : Bool) :
    edgeCount (rConf P Q hP hQ ins) (rverts P Q) ≤ 5 + 2 * Q + P := by
  unfold edgeCount
  have sub : (pairs (rverts P Q)).countP (fun p => decide ((rConf P Q hP hQ ins).edge p.1 p.2)) ≤
      (pairs (rverts P Q)).countP (fun p =>
        (decide (p.1 = 0) && decide (p.2 = 1)) || (decide (p.1 = 1) && decide (p.2 = 2)) ||
        (decide (p.1 = 2) && decide (p.2 = 3)) || (decide (p.1 = 3) && decide (p.2 = 1)) ||
        (decide (p.1 = 3) && decide (p.2 = 0)) ||
        (decide (p.1 = 0) && decide (3 < p.2 ∧ p.2 ≤ 3 + Q)) ||
        (decide (3 < p.1 ∧ p.1 ≤ 3 + Q) && decide (p.2 = 2)) ||
        (decide (3 + Q < p.1 ∧ p.1 ≤ 3 + Q + P) && decide (p.2 = 1))) := by
    apply List.countP_mono_left
    intro p _ h
    have h' : rE P Q ins p.1 p.2 := of_decide_eq_true h
    unfold rE at h'
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine Nat.le_trans sub ?_
  have prod : ∀ (A B : Nat → Bool), (pairs (rverts P Q)).countP (fun p => A p.1 && B p.2) =
      (rverts P Q).countP A * (rverts P Q).countP B := fun A B => by
    unfold pairs rverts; exact countP_pairs_prod A B _ _
  have o := fun (f g : Nat × Nat → Bool) => countP_or_le (pairs (rverts P Q)) f g
  refine Nat.le_trans (o _ _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (o _ _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (o _ _) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (o _ _) _) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (o _ _) _) _) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (o _ _) _) _) _) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (o _ _) _) _) _) _) _) _) ?_
  rw [prod (fun x => decide (x = 0)) (fun x => decide (x = 1)), prod (fun x => decide (x = 1)) (fun x => decide (x = 2)), prod (fun x => decide (x = 2)) (fun x => decide (x = 3)), prod (fun x => decide (x = 3)) (fun x => decide (x = 1)), prod (fun x => decide (x = 3)) (fun x => decide (x = 0)), prod (fun x => decide (x = 0)) (fun x => decide (3 < x ∧ x ≤ 3 + Q)), prod (fun x => decide (3 < x ∧ x ≤ 3 + Q)) (fun x => decide (x = 2)), prod (fun x => decide (3 + Q < x ∧ x ≤ 3 + Q + P)) (fun x => decide (x = 1))]
  unfold rverts
  have p0 := cnt_pt 0 (4 + P + Q)
  have p1 := cnt_pt 1 (4 + P + Q)
  have p2 := cnt_pt 2 (4 + P + Q)
  have p3 := cnt_pt 3 (4 + P + Q)
  have iq := countP_range_interval 3 (3 + Q) (4 + P + Q)
  have ip := countP_range_interval (3 + Q) (3 + Q + P) (4 + P + Q)
  have a1 : min (4 + P + Q) (3 + Q + 1) - min (4 + P + Q) (3 + 1) = Q := by omega
  have a2 : min (4 + P + Q) (3 + Q + P + 1) - min (4 + P + Q) (3 + Q + 1) = P := by omega
  rw [a1] at iq
  rw [a2] at ip
  rw [iq, ip]
  have m1 := Nat.mul_le_mul p0 p1
  have m2 := Nat.mul_le_mul p1 p2
  have m3 := Nat.mul_le_mul p2 p3
  have m4 := Nat.mul_le_mul p3 p1
  have m5 := Nat.mul_le_mul p3 p0
  have m6 := Nat.mul_le_mul_right Q p0
  have m7 := Nat.mul_le_mul_left Q p2
  have m8 := Nat.mul_le_mul_left P p1
  omega

open Classical in
include hP hQ in
theorem rf_edgeCount_ge (ins : Bool) :
    P ≤ edgeCount (rConf P Q hP hQ ins) (rverts P Q) ∧
    Q ≤ edgeCount (rConf P Q hP hQ ins) (rverts P Q) := by
  unfold edgeCount
  have prod : ∀ (A B : Nat → Bool), (pairs (rverts P Q)).countP (fun p => A p.1 && B p.2) =
      (rverts P Q).countP A * (rverts P Q).countP B := fun A B => by
    unfold pairs rverts; exact countP_pairs_prod A B _ _
  constructor
  · have mono : (pairs (rverts P Q)).countP (fun p =>
        decide (3 + Q < p.1 ∧ p.1 ≤ 3 + Q + P) && decide (p.2 = 1)) ≤
        (pairs (rverts P Q)).countP (fun p => decide ((rConf P Q hP hQ ins).edge p.1 p.2)) := by
      apply List.countP_mono_left
      intro p _ h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      show decide (rE P Q ins p.1 p.2) = true
      simp only [decide_eq_true_eq]
      unfold rE
      omega
    refine Nat.le_trans ?_ mono
    rw [prod (fun x => decide (3 + Q < x ∧ x ≤ 3 + Q + P)) (fun x => decide (x = 1))]
    unfold rverts
    rw [countP_range_interval (3 + Q) (3 + Q + P)]
    have a2 : min (4 + P + Q) (3 + Q + P + 1) - min (4 + P + Q) (3 + Q + 1) = P := by omega
    have c1 : (List.range (4 + P + Q)).countP (fun x => decide (x = 1)) = 1 := by
      have := countP_range_interval 0 1 (4 + P + Q)
      have e : (fun x : Nat => decide (0 < x ∧ x ≤ 1)) = (fun x => decide (x = 1)) := by
        funext x; simp only [decide_eq_decide]; omega
      rw [e] at this; rw [this]; omega
    rw [a2, c1]; omega
  · have mono : (pairs (rverts P Q)).countP (fun p =>
        decide (3 < p.1 ∧ p.1 ≤ 3 + Q) && decide (p.2 = 2)) ≤
        (pairs (rverts P Q)).countP (fun p => decide ((rConf P Q hP hQ ins).edge p.1 p.2)) := by
      apply List.countP_mono_left
      intro p _ h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      show decide (rE P Q ins p.1 p.2) = true
      simp only [decide_eq_true_eq]
      unfold rE
      omega
    refine Nat.le_trans ?_ mono
    rw [prod (fun x => decide (3 < x ∧ x ≤ 3 + Q)) (fun x => decide (x = 2))]
    unfold rverts
    rw [countP_range_interval 3 (3 + Q)]
    have a1 : min (4 + P + Q) (3 + Q + 1) - min (4 + P + Q) (3 + 1) = Q := by omega
    have c2 : (List.range (4 + P + Q)).countP (fun x => decide (x = 2)) = 1 := by
      have := countP_range_interval 1 2 (4 + P + Q)
      have e : (fun x : Nat => decide (1 < x ∧ x ≤ 2)) = (fun x => decide (x = 2)) := by
        funext x; simp only [decide_eq_decide]; omega
      rw [e] at this; rw [this]; omega
    rw [a1, c2]; omega

end

end LNF.Irreducible
