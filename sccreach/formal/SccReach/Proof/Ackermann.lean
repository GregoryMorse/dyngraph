module

/-! X11: the Ackermann hierarchy, the inverse `alpha`, and the level/iteration indices of the potential function of the
amortized analysis of union by rank with path compression (Tarjan 1975; the presentation of Cormen, Leiserson, Rivest and Stein,
section 21.4).

`A k j` is `A_k(j)`: `A_0(j) = j + 1` and `A_{k+1}(j) = A_k^{(j+1)}(j)` (`j + 1` fold iterations of `A_k` starting at `j`).
`alpha n` is the least `k` with `n <= A_k(1)`. For a node of rank `r >= 1` whose parent has rank `rp > r`:
* `level r rp` is the largest `k` with `A_k(r) <= rp`;
* `iter r rp` is the largest `i` with `A_level^{(i)}(r) <= rp`;
* `D r rp = level * r + iter` is the "deficit"; the potential of the node is `alpha n * r - D r rp`.

The lemmas: `A` is strictly increasing in `j`, non-decreasing in `k`, `A k j >= j + k + 1` for `j >= 1`
(`A_mono_j`, `A_mono_k`, `A_ge`); `level < alpha n` when `rp < n` (`level_lt_alpha`); `1 <= iter <= r`; `D <= alpha n * r`; `D` is
monotone in `rp` (`D_mono`); and the key step (`D_key`): if a node `x` of rank `r` with parent rank `rp` has an ancestor `y`
(rank `ry >= rp`, parent rank `rpy`) of the same level, and `x` is re-parented to a node of rank `rr >= rpy`, then `D` strictly
increases. -/

namespace SccReach

public section

open Classical

namespace Ack

/-- `itr f i x = f^{(i)}(x)`. -/
@[expose] def itr (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | i + 1, x => itr f i (f x)

theorem itr_succ' (f : Nat → Nat) (i x : Nat) : itr f (i + 1) x = f (itr f i x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    have h1 : itr f (i + 1 + 1) x = itr f (i + 1) (f x) := rfl
    have h2 : itr f (i + 1) x = itr f i (f x) := rfl
    rw [h1, h2]
    exact ih (f x)

theorem itr_add (f : Nat → Nat) (a b x : Nat) : itr f (a + b) x = itr f b (itr f a x) := by
  induction a generalizing x with
  | zero => simp [itr]
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]
    show itr f (a + b) (f x) = _
    rw [ih (f x)]
    rfl

theorem itr_ge {f : Nat → Nat} (hf : ∀ x, x < f x) (i x : Nat) : x + i ≤ itr f i x := by
  induction i generalizing x with
  | zero => simp [itr]
  | succ i ih =>
    have h1 : itr f (i + 1) x = itr f i (f x) := rfl
    rw [h1]
    have := ih (f x)
    have := hf x
    omega

theorem itr_strict {f : Nat → Nat} (hf : ∀ x y, x < y → f x < f y) (i : Nat) :
    ∀ x y, x < y → itr f i x < itr f i y := by
  induction i with
  | zero => intro x y h; exact h
  | succ i ih => intro x y h; exact ih (f x) (f y) (hf x y h)

theorem itr_lt_idx {f : Nat → Nat} (hf : ∀ x, x < f x) {i i' : Nat} (h : i < i') (x : Nat) : itr f i x < itr f i' x := by
  obtain ⟨d, rfl⟩ : ∃ d, i' = i + (d + 1) := ⟨i' - i - 1, by omega⟩
  rw [itr_add]
  have := itr_ge hf (d + 1) (itr f i x)
  omega

theorem itr_le_idx {f : Nat → Nat} (hf : ∀ x, x < f x) {i i' : Nat} (h : i ≤ i') (x : Nat) : itr f i x ≤ itr f i' x := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · rw [h]; exact Nat.le_refl _
  · exact Nat.le_of_lt (itr_lt_idx hf h x)

/-- The Ackermann hierarchy. -/
@[expose] def A : Nat → Nat → Nat
  | 0, j => j + 1
  | k + 1, j => itr (A k) (j + 1) j

theorem A_zero (j : Nat) : A 0 j = j + 1 := rfl
theorem A_succ (k j : Nat) : A (k + 1) j = itr (A k) (j + 1) j := rfl

theorem A_gt : ∀ (k j : Nat), j < A k j := by
  intro k
  induction k with
  | zero => intro j; exact Nat.lt_succ_self j
  | succ k ih =>
    intro j
    rw [A_succ]
    have := itr_ge ih (j + 1) j
    omega

theorem A_strict_succ : ∀ (k j : Nat), A k j < A k (j + 1) := by
  intro k
  induction k with
  | zero => intro j; simp [A_zero]
  | succ k ih =>
    intro j
    rw [A_succ, A_succ]
    have h1 : itr (A k) (j + 1 + 1) (j + 1) = itr (A k) (j + 1) (A k (j + 1)) := rfl
    rw [h1]
    have hs : ∀ x y, x < y → A k x < A k y := by
      intro x y hxy
      induction y with
      | zero => omega
      | succ y ihy =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hxy) with h | h
        · rw [h]; exact ih y
        · exact Nat.lt_trans (ihy h) (ih y)
    exact itr_strict hs (j + 1) j (A k (j + 1)) (Nat.lt_trans (Nat.lt_succ_self j) (A_gt k (j + 1)))

theorem A_strict (k : Nat) {j j' : Nat} (h : j < j') : A k j < A k j' := by
  induction j' with
  | zero => omega
  | succ y ihy =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with h | h
    · rw [h]; exact A_strict_succ k y
    · exact Nat.lt_trans (ihy h) (A_strict_succ k y)

theorem A_mono_j (k : Nat) {j j' : Nat} (h : j ≤ j') : A k j ≤ A k j' := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · rw [h]; exact Nat.le_refl _
  · exact Nat.le_of_lt (A_strict k h)

theorem A_mono_k_succ (k j : Nat) : A k j ≤ A (k + 1) j := by
  rw [A_succ]
  have h1 : itr (A k) (j + 1) j = itr (A k) j (A k j) := rfl
  rw [h1]
  have := itr_ge (A_gt k) j (A k j)
  omega

theorem A_mono_k {k k' : Nat} (h : k ≤ k') (j : Nat) : A k j ≤ A k' j := by
  obtain ⟨d, rfl⟩ : ∃ d, k' = k + d := ⟨k' - k, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega)) (A_mono_k_succ (k + d) j)

theorem A_ge : ∀ (k j : Nat), 1 ≤ j → j + k + 1 ≤ A k j := by
  intro k
  induction k with
  | zero => intro j _; simp [A_zero]
  | succ k ih =>
    intro j hj
    rw [A_succ]
    have h1 : itr (A k) (j + 1) j = itr (A k) j (A k j) := rfl
    rw [h1]
    have := itr_ge (A_gt k) j (A k j)
    have := ih j hj
    omega

/-- `A_4(1)` is astronomically large; the first values are small: `A_3(1) = 2047`. -/
theorem A_3_one : A 3 1 = 2047 := by decide +kernel

/-! ### The inverse -/

/-- The largest `m <= n` satisfying `P`, or `0`. -/
noncomputable def fg (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => if P (n + 1) then n + 1 else fg P n

theorem fg_le (P : Nat → Prop) (n : Nat) : fg P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold fg
    by_cases h : P (n + 1)
    · rw [if_pos h]; exact Nat.le_refl _
    · rw [if_neg h]; exact Nat.le_succ_of_le ih

theorem fg_spec (P : Nat → Prop) (h0 : P 0) (n : Nat) : P (fg P n) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    unfold fg
    by_cases h : P (n + 1)
    · rw [if_pos h]; exact h
    · rw [if_neg h]; exact ih

theorem fg_ge (P : Nat → Prop) {m n : Nat} (hmn : m ≤ n) (hm : P m) : m ≤ fg P n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold fg
    by_cases h : P (n + 1)
    · rw [if_pos h]; exact hmn
    · rw [if_neg h]
      have : m ≠ n + 1 := fun e => h (e ▸ hm)
      exact ih (by omega)

theorem exists_alpha (n : Nat) : ∃ k, n ≤ A k 1 := ⟨n, by have := A_ge n 1 (Nat.le_refl _); omega⟩

theorem least_ex (P : Nat → Prop) : ∀ k, P k → ∃ m, P m ∧ ∀ j, j < m → ¬ P j := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    by_cases h : ∃ j, j < k ∧ P j
    · obtain ⟨j, hj, hPj⟩ := h
      exact ih j hj hPj
    · exact ⟨k, hk, fun j hj hPj => h ⟨j, hj, hPj⟩⟩

/-- The search for the least `k' >= k` with `n <= A_k'(1)`, with fuel. -/
@[expose] def alphaF (n : Nat) : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k => if n ≤ A k 1 then k else alphaF n f (k + 1)

theorem alphaF_spec (n : Nat) : ∀ (f k : Nat), n ≤ A (k + f) 1 →
    n ≤ A (alphaF n f k) 1 ∧ k ≤ alphaF n f k ∧ ∀ j, k ≤ j → j < alphaF n f k → ¬ n ≤ A j 1 := by
  intro f
  induction f with
  | zero =>
    intro k h
    refine ⟨h, Nat.le_refl _, fun j h1 h2 => absurd h2 (Nat.not_lt.2 h1)⟩
  | succ f ih =>
    intro k h
    unfold alphaF
    by_cases hk : n ≤ A k 1
    · rw [if_pos hk]
      exact ⟨hk, Nat.le_refl _, fun j h1 h2 => absurd h2 (Nat.not_lt.2 h1)⟩
    · rw [if_neg hk]
      have h' : n ≤ A (k + 1 + f) 1 := by
        have : k + 1 + f = k + (f + 1) := by omega
        rw [this]; exact h
      obtain ⟨a, b, c⟩ := ih (k + 1) h'
      refine ⟨a, by omega, fun j h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · rw [← e]; exact hk
      · exact c j e h2

/-- The inverse Ackermann function: the least `k` with `n <= A_k(1)`. -/
@[expose] def alpha (n : Nat) : Nat := alphaF n n 0

theorem alpha_spec (n : Nat) : n ≤ A (alpha n) 1 ∧ ∀ j, j < alpha n → ¬ n ≤ A j 1 := by
  have h : n ≤ A (0 + n) 1 := by rw [Nat.zero_add]; have := A_ge n 1 (Nat.le_refl _); omega
  obtain ⟨a, _, c⟩ := alphaF_spec n n 0 h
  exact ⟨a, fun j hj => c j (Nat.zero_le _) hj⟩

theorem le_A_alpha (n : Nat) : n ≤ A (alpha n) 1 := (alpha_spec n).1

theorem alpha_le {n k : Nat} (h : n ≤ A k 1) : alpha n ≤ k := by
  apply Nat.le_of_not_lt
  intro hlt
  exact (alpha_spec n).2 k hlt h

theorem alpha_of_le_2047 {n : Nat} (h : n ≤ 2047) : alpha n ≤ 3 := alpha_le (by rw [A_3_one]; exact h)

/-! ### Level and iteration index -/

/-- The level of a node of rank `r` whose parent has rank `rp`: the largest `k` with `A_k(r) <= rp`. -/
noncomputable def level (r rp : Nat) : Nat := fg (fun k => A k r ≤ rp) rp

/-- The iteration index: the largest `i <= r` with `A_level^{(i)}(r) <= rp`. -/
noncomputable def iter (r rp : Nat) : Nat := fg (fun i => itr (A (level r rp)) i r ≤ rp) r

/-- The deficit `level * r + iter`. -/
noncomputable def D (r rp : Nat) : Nat := level r rp * r + iter r rp

section
variable {r rp : Nat}

theorem level_spec (hrp : r < rp) : A (level r rp) r ≤ rp :=
  fg_spec (fun k => A k r ≤ rp) (by simp [A_zero]; omega) rp

theorem level_next (hr : 1 ≤ r) (hrp : r < rp) : rp < A (level r rp + 1) r := by
  refine Classical.byContradiction fun hc => ?_
  have hc : A (level r rp + 1) r ≤ rp := Nat.not_lt.mp hc
  have h2 := A_ge (level r rp + 1) r hr
  have : level r rp + 1 ≤ level r rp := fg_ge (fun k => A k r ≤ rp) (by omega) hc
  omega

theorem level_mono (hrp : r < rp) {rp' : Nat} (h : rp ≤ rp') : level r rp ≤ level r rp' :=
  fg_ge (fun k => A k r ≤ rp') (Nat.le_trans (fg_le _ _) h) (Nat.le_trans (level_spec hrp) h)

theorem level_lt_alpha {n : Nat} (hr : 1 ≤ r) (hrp : r < rp) (hn : rp < n) : level r rp < alpha n := by
  refine Classical.byContradiction fun hc => ?_
  have hc : alpha n ≤ level r rp := Nat.not_lt.mp hc
  have h1 := A_mono_k hc r
  have h2 := A_mono_j (alpha n) hr
  have h3 := le_A_alpha n
  have h4 := level_spec hrp
  omega

theorem iter_spec (hrp : r < rp) : itr (A (level r rp)) (iter r rp) r ≤ rp :=
  fg_spec (fun i => itr (A (level r rp)) i r ≤ rp) (by simp [itr]; omega) r

theorem iter_pos (hr : 1 ≤ r) (hrp : r < rp) : 1 ≤ iter r rp :=
  fg_ge (fun i => itr (A (level r rp)) i r ≤ rp) hr (by
    show itr (A (level r rp)) 1 r ≤ rp
    exact level_spec hrp)

theorem iter_le : iter r rp ≤ r := fg_le _ _

theorem iter_next (hr : 1 ≤ r) (hrp : r < rp) : rp < itr (A (level r rp)) (iter r rp + 1) r := by
  by_cases h : iter r rp < r
  · refine Classical.byContradiction fun hc => ?_
    have hc := Nat.not_lt.mp hc
    have : iter r rp + 1 ≤ iter r rp :=
      fg_ge (fun i => itr (A (level r rp)) i r ≤ rp) (by omega) hc
    omega
  · have he : iter r rp = r := Nat.le_antisymm iter_le (Nat.le_of_not_lt h)
    rw [he]
    exact level_next hr hrp

theorem D_le {n : Nat} (hr : 1 ≤ r) (hrp : r < rp) (hn : rp < n) : D r rp ≤ alpha n * r := by
  have hl := level_lt_alpha hr hrp hn
  have h1 : (level r rp + 1) * r ≤ alpha n * r := Nat.mul_le_mul_right r hl
  have h2 : (level r rp + 1) * r = level r rp * r + r := by rw [Nat.add_mul, Nat.one_mul]
  have h3 : iter r rp ≤ r := iter_le
  unfold D
  omega

theorem iter_mono_of_level_eq (hrp : r < rp) {rp' : Nat} (h : rp ≤ rp') (hl : level r rp = level r rp') :
    iter r rp ≤ iter r rp' := by
  apply fg_ge (fun i => itr (A (level r rp')) i r ≤ rp') (fg_le _ _)
  show itr (A (level r rp')) (iter r rp) r ≤ rp'
  rw [← hl]
  exact Nat.le_trans (iter_spec hrp) h

theorem D_mono (hr : 1 ≤ r) (hrp : r < rp) {rp' : Nat} (h : rp ≤ rp') : D r rp ≤ D r rp' := by
  have hl := level_mono hrp h
  rcases Nat.eq_or_lt_of_le hl with he | hlt
  · have := iter_mono_of_level_eq hrp h he
    unfold D
    rw [he]
    omega
  · have h1 : (level r rp + 1) * r ≤ level r rp' * r := Nat.mul_le_mul_right r hlt
    have h2 : (level r rp + 1) * r = level r rp * r + r := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : iter r rp ≤ r := iter_le
    unfold D
    omega

end

/-- The key step: `x` (rank `r`, parent rank `rp`) has an ancestor `y` (rank `ry >= rp`, parent rank `rpy`) of the same level;
re-parenting `x` to a node of rank `rr >= rpy` strictly increases the deficit of `x`. -/
theorem D_key {r rp ry rpy rr : Nat} (hr : 1 ≤ r) (hrp : r < rp) (hry : rp ≤ ry) (hyp : ry < rpy)
    (hlev : level r rp = level ry rpy) (hrr : rpy ≤ rr) : D r rp < D r rr := by
  have hry1 : 1 ≤ ry := by omega
  have hyr : ry < rpy := hyp
  have hrrp : rp ≤ rr := by omega
  have hrr' : r < rr := by omega
  -- A_k(ry) <= rpy for k = level of y = level of x
  have hy1 : A (level r rp) ry ≤ rpy := by rw [hlev]; exact level_spec hyr
  -- the chain A_k(v) <= A_k(rp) <= A_k(ry) <= rpy <= rr, where v = A_k^{(i)}(r)
  have hv : itr (A (level r rp)) (iter r rp) r ≤ rp := iter_spec hrp
  have h1 : A (level r rp) (itr (A (level r rp)) (iter r rp) r) ≤ A (level r rp) ry :=
    A_mono_j _ (Nat.le_trans hv hry)
  have hQ : itr (A (level r rp)) (iter r rp + 1) r ≤ rr := by
    rw [itr_succ']
    omega
  have hlvl := level_mono hrp hrrp
  have hD : D r rp = level r rp * r + iter r rp := rfl
  have hDr : D r rr = level r rr * r + iter r rr := rfl
  rcases Nat.eq_or_lt_of_le hlvl with he | hlt
  · -- same level: the iteration index increases
    have hile : iter r rp < r := by
      refine Classical.byContradiction fun hc => ?_
      have hc : iter r rp = r := Nat.le_antisymm iter_le (Nat.le_of_not_lt hc)
      rw [hc] at hQ
      have hA : A (level r rp + 1) r ≤ rr := hQ
      have : level r rp + 1 ≤ level r rr :=
        fg_ge (fun k => A k r ≤ rr) (by have := A_ge (level r rp + 1) r hr; omega) hA
      omega
    have : iter r rp + 1 ≤ iter r rr := by
      apply fg_ge (fun i => itr (A (level r rr)) i r ≤ rr) (by omega)
      show itr (A (level r rr)) (iter r rp + 1) r ≤ rr
      rw [← he]
      exact hQ
    rw [hD, hDr, ← he]
    omega
  · have h1 : (level r rp + 1) * r ≤ level r rr * r := Nat.mul_le_mul_right r hlt
    have h2 : (level r rp + 1) * r = level r rp * r + r := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : iter r rp ≤ r := iter_le
    have h4 : 1 ≤ iter r rr := iter_pos hr hrr'
    rw [hD, hDr]
    omega

end Ack

end

end SccReach
