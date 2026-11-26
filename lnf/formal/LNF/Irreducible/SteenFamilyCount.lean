module

public import LNF.Irreducible.SteenFamily
public import LNF.Irreducible.SglConvO

public section

/-! Steensgaard's region recursion: the lower-bound family, counting (round M05, part 3).

The family of `SteenFamily` (`k` nested two-entry loops, `2k + 1` vertices, `e ≤ 4(2k+1)` edges) makes `k` nested
calls, the call on `R_i` costing `|R_i| + e(R_i) ≥ 3(k - i)`.  Summing, the recursion's work is at least
`3k(k+1)/2`, while the graph has `Θ(k)` edges: **the work is `Ω(k·e)`** (`family_lower_bound`:
`k·e ≤ 6·work`).  With the general bound `steen_total_cost` (work `≤ depth·(n + e)`) the family shows that the
per-query cost is `depth × edges`, not linear in the edges. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem countP_append (P : Nat → Prop) : ∀ l1 l2 : List Nat, countP P (l1 ++ l2) = countP P l1 + countP P l2 := by
  intro l1 l2
  induction l1 with
  | nil => show countP P l2 = 0 + countP P l2; omega
  | cons a l ih =>
    show (if P a then 1 else 0) + countP P (l ++ l2) = ((if P a then 1 else 0) + countP P l) + countP P l2
    rw [ih]; omega

theorem tsum_append (h : Nat → Nat) : ∀ l1 l2 : List Nat, tsum h (l1 ++ l2) = tsum h l1 + tsum h l2 := by
  intro l1 l2
  induction l1 with
  | nil => show tsum h l2 = 0 + tsum h l2; omega
  | cons a l ih =>
    show h a + tsum h (l ++ l2) = (h a + tsum h l) + tsum h l2
    rw [ih]; omega

theorem tsum_ind_ge_one {P : Nat → Prop} {w : Nat} (hp : P w) : ∀ l : List Nat, w ∈ l → 1 ≤ tsum (ind P (fun _ => 1)) l := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons a l ih =>
    intro h
    show 1 ≤ ind P (fun _ => 1) a + tsum (ind P (fun _ => 1)) l
    rcases List.mem_cons.mp h with e | e
    · subst e
      have : ind P (fun _ => 1) w = 1 := by unfold ind; exact if_pos hp
      omega
    · have := ih e
      omega

/-- The vertices of the family. -/
def famV (k : Nat) : List Nat := List.range (2 * k + 1)

/-- The work of a call on the region `S`: vertices plus edges inside. -/
noncomputable def wregL (k : Nat) (S : Nat → Prop) : Nat :=
  countP S (famV k) + tsum (fun u => tsum (ind (fun w => S u ∧ S w ∧ famE k u w) (fun _ => 1)) (famV k)) (famV k)

/-- The number of edges of the family. -/
noncomputable def famEdges (k : Nat) : Nat := tsum (fun u => tsum (ind (famE k u) (fun _ => 1)) (famV k)) (famV k)

/-- The total work of the `k` calls. -/
noncomputable def famTotal (k : Nat) : Nat := tsum (fun i => wregL k (famR k i)) (List.range k)

theorem count_R (k i : Nat) : ∀ n, countP (famR k i) (List.range n) = min n (2 * k + 1) - min n (2 * i + 1) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, countP_append, ih]
    show _ + ((if famR k i n then 1 else 0) + 0) = _
    unfold famR
    by_cases p : 2 * i < n ∧ n ≤ 2 * k
    · rw [if_pos p]; omega
    · rw [if_neg p]; omega

theorem count_RE (k i : Nat) : ∀ n, countP (fun u => famR k i u ∧ u % 2 = 0) (List.range n) =
    (min n (2 * k + 1) + 1) / 2 - (min n (2 * i + 1) + 1) / 2 := by
  intro n
  induction n with
  | zero => show 0 = (min 0 (2 * k + 1) + 1) / 2 - (min 0 (2 * i + 1) + 1) / 2; omega
  | succ n ih =>
    rw [List.range_succ, countP_append, ih]
    unfold famR
    by_cases p : (2 * i < n ∧ n ≤ 2 * k) ∧ n % 2 = 0
    · have e : countP (fun u => (2 * i < u ∧ u ≤ 2 * k) ∧ u % 2 = 0) [n] = 1 := by
        simp only [countP, if_pos p, Nat.add_zero]
      rw [e]; omega
    · have e : countP (fun u => (2 * i < u ∧ u ≤ 2 * k) ∧ u % 2 = 0) [n] = 0 := by
        simp only [countP, if_neg p, Nat.add_zero]
      rw [e]; omega

theorem wregL_ge {k i : Nat} (hi : i ≤ k) : 3 * (k - i) ≤ wregL k (famR k i) := by
  unfold wregL
  have c1 : countP (famR k i) (famV k) = 2 * (k - i) := by
    unfold famV
    rw [count_R]
    omega
  have c2 : countP (fun u => famR k i u ∧ u % 2 = 0) (famV k) = k - i := by
    unfold famV
    rw [count_RE]
    omega
  have e : tsum (ind (fun u => famR k i u ∧ u % 2 = 0) (fun _ => 1)) (famV k) ≤
      tsum (fun u => tsum (ind (fun w => famR k i u ∧ famR k i w ∧ famE k u w) (fun _ => 1)) (famV k)) (famV k) := by
    refine tsum_mono (famV k) (fun u hu => ?_)
    by_cases p : famR k i u ∧ u % 2 = 0
    · have : ind (fun u => famR k i u ∧ u % 2 = 0) (fun _ => 1) u = 1 := by unfold ind; exact if_pos p
      rw [this]
      obtain ⟨⟨a, b⟩, c⟩ := p
      have hu' : u ∈ famV k := hu
      unfold famV at hu'
      rw [List.mem_range] at hu'
      refine tsum_ind_ge_one (w := u - 1) ⟨⟨a, b⟩, ⟨by omega, by omega⟩, ?_⟩ (famV k) ?_
      all_goals first
        | (unfold famV; rw [List.mem_range]; omega)
        | (simp only [famE]; omega)
    · have : ind (fun u => famR k i u ∧ u % 2 = 0) (fun _ => 1) u = 0 := by unfold ind; exact if_neg p
      rw [this]
      exact Nat.zero_le _
  rw [tsum_ind_one_eq_countP', c2] at e
  omega
where
  tsum_ind_one_eq_countP' : ∀ (P : Nat → Prop) (l : List Nat), tsum (ind P (fun _ => 1)) l = countP P l := by
    intro P l
    induction l with
    | nil => rfl
    | cons a l ih =>
      show ind P (fun _ => 1) a + tsum (ind P (fun _ => 1)) l = (if P a then 1 else 0) + countP P l
      rw [ih]; rfl

theorem tsum_ind_le_one' {P : Nat → Prop} (uniq : ∀ a b, P a → P b → a = b) (k : Nat) :
    tsum (ind P (fun _ => 1)) (famV k) ≤ 1 :=
  tsum_ind_le_one uniq (famV k) (List.nodup_range)

theorem famE_cand {k u w : Nat} (h : famE k u w) : w = u + 1 ∨ w = u + 2 ∨ w + 1 = u ∨ w + 2 = u := by
  simp only [famE] at h
  omega

theorem inner_le_four (k u : Nat) : tsum (ind (famE k u) (fun _ => 1)) (famV k) ≤ 4 := by
  have h1 := tsum_ind_le_one' (P := fun w => w = u + 1) (fun a b ha hb => ha.trans hb.symm) k
  have h2 := tsum_ind_le_one' (P := fun w => w = u + 2) (fun a b ha hb => ha.trans hb.symm) k
  have h3 := tsum_ind_le_one' (P := fun w => w + 1 = u) (fun a b ha hb => by omega) k
  have h4 := tsum_ind_le_one' (P := fun w => w + 2 = u) (fun a b ha hb => by omega) k
  have le : tsum (ind (famE k u) (fun _ => 1)) (famV k) ≤
      tsum (fun w => ind (fun w => w = u + 1) (fun _ => 1) w + ind (fun w => w = u + 2) (fun _ => 1) w +
        ind (fun w => w + 1 = u) (fun _ => 1) w + ind (fun w => w + 2 = u) (fun _ => 1) w) (famV k) := by
    refine tsum_mono (famV k) (fun w _ => ?_)
    unfold ind
    by_cases p : famE k u w
    · rw [if_pos p]
      rcases famE_cand p with e | e | e | e
      · rw [if_pos e]; omega
      · rw [if_pos e]; omega
      · rw [if_pos e]; omega
      · rw [if_pos e]; omega
    · rw [if_neg p]; omega
  rw [tsum_add, tsum_add, tsum_add] at le
  omega

theorem famEdges_le (k : Nat) : famEdges k ≤ 8 * k + 4 := by
  unfold famEdges
  have : tsum (fun u => tsum (ind (famE k u) (fun _ => 1)) (famV k)) (famV k) ≤ tsum (fun _ => 4) (famV k) :=
    tsum_mono (famV k) (fun u _ => inner_le_four k u)
  have e : tsum (fun _ => 4) (famV k) = 4 * (2 * k + 1) := by
    have : tsum (fun _ => 4) (famV k) = tsum (fun _ => 4 * 1) (famV k) := rfl
    rw [this, tsum_mul (h := fun _ => 1), tsum_one]
    unfold famV
    simp
  omega

/-- `dec k i = k - i`. -/
def dec (k i : Nat) : Nat := k - i

theorem sum_dec (k : Nat) : 2 * tsum (dec k) (List.range k) = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : tsum (dec (k + 1)) (List.range (k + 1)) = tsum (dec k) (List.range k) + (k + 1) := by
      rw [List.range_succ, tsum_append]
      have a : tsum (dec (k + 1)) (List.range k) = tsum (fun i => dec k i + 1) (List.range k) :=
        tsum_congr _ (fun i hi => by rw [List.mem_range] at hi; unfold dec; omega)
      rw [a, tsum_add, tsum_one, List.length_range]
      show _ + _ + (dec (k + 1) k + 0) = _
      unfold dec
      omega
    rw [e]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at ih ⊢
    omega

theorem famTotal_ge (k : Nat) : 3 * tsum (dec k) (List.range k) ≤ famTotal k := by
  unfold famTotal
  rw [← tsum_mul]
  exact tsum_mono _ (fun i hi => wregL_ge (by rw [List.mem_range] at hi; omega))

/-- **The lower-bound family.**  For every `k ≥ 1`, the recursion on the family of `k` nested two-entry loops makes
`k` calls (`family_reg`), and its total work `famTotal` satisfies `k · e ≤ 6 · work`: the work is `Ω(k·e)` while the
graph has only `e = Θ(k)` edges (`famEdges_le`). -/
theorem family_lower_bound (k : Nat) :
    (∀ i, i < k → SteenReg (famE k) 0 (famR k 0) (famA i) (famR k i)) ∧
    famEdges k ≤ 8 * k + 4 ∧ 3 * (k * (k + 1)) ≤ 2 * famTotal k ∧ k * famEdges k ≤ 6 * famTotal k := by
  have a := famTotal_ge k
  have b := sum_dec k
  have c := famEdges_le k
  have d := Nat.mul_le_mul_left k c
  have e1 : k * (8 * k + 4) = 8 * (k * k) + 4 * k := by
    rw [Nat.mul_add, Nat.mul_left_comm k 8 k, Nat.mul_comm k 4]
  have e2 : k * (k + 1) = k * k + k := by rw [Nat.mul_add, Nat.mul_one]
  refine ⟨family_reg k, c, by omega, ?_⟩
  omega

end LNF.Irreducible
