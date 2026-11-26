module

public import SccReach.Complexity.DeleteLemmas
public import SccReach.Complexity.Halves

/-! Space (R38; COR-20, COR-22, E16). For a valid state the member sets of the roots partition the vertices
(`members_total_eq_n`), and the reach sets of the roots store at most `n (n + 1) / 2` entries in total
(`reachStorage_le_tri`): with `U t` the roots that reach `t` and `a t = |U t|`, the number of vertices with `a t >= m` is at
most `n + 1 - m`. -/

namespace SccReach

public section

open Classical

namespace Complexity

namespace Space

variable {n : Nat}

/-- Total size of the member sets of the roots. -/
@[expose] noncomputable def membersTotal (st : State n) : Nat := sumOver st.dom fun r => (st.scc r).card

/-- Total size of the reach sets of the roots. -/
@[expose] noncomputable def reachStorage (st : State n) : Nat := sumOver st.dom fun r => (st.reach r).card

theorem ind_congr (p q : Prop) [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then 1 else 0 : Nat) = (if q then 1 else 0 : Nat) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.2 hq))]

theorem card_add_le (A B : VSet n) (h : ∀ v, v ∈ A → v ∉ B) : A.card + B.card ≤ n := by
  rw [Digraph.card_eq_sum A, Digraph.card_eq_sum B, ← Digraph.sum_add]
  calc _ ≤ ((List.finRange n).map fun _ => 1).sum := by
        apply Digraph.sum_le
        intro v _
        by_cases hA : v ∈ A
        · rw [if_pos hA, if_neg (h v hA)]; exact Nat.le_refl _
        · rw [if_neg hA]
          by_cases hB : v ∈ B
          · rw [if_pos hB]; exact Nat.le_refl _
          · rw [if_neg hB]; exact Nat.zero_le _
    _ = n := by rw [Digraph.sum_const, List.length_finRange, Nat.mul_one]

theorem exists_min (P : Nat → Prop) : ∀ j, P j → ∃ i, P i ∧ ∀ k, P k → i ≤ k := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    by_cases h : ∃ k, k < j ∧ P k
    · obtain ⟨k, hk, hPk⟩ := h
      exact ih k hk hPk
    · refine ⟨j, hj, fun k hk => ?_⟩
      by_cases hkj : j ≤ k
      · exact hkj
      · exact absurd ⟨k, by omega, hk⟩ h

theorem eq_of_subset_card_le {A B : VSet n} (h : A ⊆ B) (hc : B.card ≤ A.card) : B ⊆ A := by
  intro v hv
  by_cases hA : v ∈ A
  · exact hA
  · have := VSet.card_lt_of_ssubset h hv hA
    omega

/-- The member sets of the roots cover every vertex exactly once. -/
theorem members_total_eq_n {G : Digraph n} {st : State n} (hI : Inv G st) : membersTotal st = n := by
  unfold membersTotal sumOver
  let F : Fin n → Fin n → Nat := fun r w => if r = st.find w then 1 else 0
  have e1 : (List.finRange n).map (fun r => if r ∈ st.dom then (st.scc r).card else 0) =
      (List.finRange n).map (fun r => ((List.finRange n).map fun w => F r w).sum) := by
    apply List.map_congr_left
    intro r _
    by_cases hr : r ∈ st.dom
    · rw [if_pos hr, Digraph.card_eq_sum]
      apply congrArg
      apply List.map_congr_left
      intro w _
      show _ = if r = st.find w then 1 else 0
      apply ind_congr
      rw [hI.scc_eq r hr w]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · rw [if_neg hr]
      have : ∀ w ∈ List.finRange n, F r w = 0 := by
        intro w _
        show (if r = st.find w then 1 else 0) = 0
        have : r ≠ st.find w := fun h => hr (h ▸ hI.find_mem_dom w)
        rw [if_neg this]
      rw [List.map_congr_left this, Digraph.sum_const, Nat.mul_zero]
  rw [e1, Digraph.sum_comm F]
  have e2 : ∀ w ∈ List.finRange n, ((List.finRange n).map fun r => F r w).sum = 1 := by
    intro w _
    show ((List.finRange n).map fun r => if r = st.find w then 1 else 0).sum = 1
    rw [sum_single (st.find w) 1 _ (List.nodup_finRange n), if_pos (List.mem_finRange _)]
  rw [List.map_congr_left e2, Digraph.sum_const, List.length_finRange, Nat.mul_one]

/-! ### The reach storage -/

/-- The roots that reach `t` (by a path of length at least one). -/
@[expose] def U (G : Digraph n) (st : State n) (t : Fin n) : VSet n :=
  VSet.ofPred fun r => r ∈ st.dom ∧ G.Reaches r t

/-- The number of roots that reach `t`. -/
@[expose] noncomputable def acount (G : Digraph n) (st : State n) (t : Fin n) : Nat := (U G st t).card

theorem reachStorage_eq {G : Digraph n} {st : State n} (hI : Inv G st) :
    reachStorage st = ((List.finRange n).map fun t => acount G st t).sum := by
  unfold reachStorage sumOver acount
  let F : Fin n → Fin n → Nat := fun r t => if (r ∈ st.dom ∧ G.Reaches r t) then 1 else 0
  have e1 : (List.finRange n).map (fun r => if r ∈ st.dom then (st.reach r).card else 0) =
      (List.finRange n).map (fun r => ((List.finRange n).map fun t => F r t).sum) := by
    apply List.map_congr_left
    intro r _
    by_cases hr : r ∈ st.dom
    · rw [if_pos hr, Digraph.card_eq_sum]
      apply congrArg
      apply List.map_congr_left
      intro t _
      show _ = if (r ∈ st.dom ∧ G.Reaches r t) then 1 else 0
      apply ind_congr
      have hf : st.find r = r := (hI.dom_iff r).1 hr
      have := hI.reach_correct r t
      rw [hf] at this
      exact ⟨fun h => ⟨hr, this.1 h⟩, fun h => this.2 h.2⟩
    · rw [if_neg hr]
      have : ∀ t ∈ List.finRange n, F r t = 0 := by
        intro t _
        show (if (r ∈ st.dom ∧ G.Reaches r t) then 1 else 0) = 0
        rw [if_neg (fun h => hr h.1)]
      rw [List.map_congr_left this, Digraph.sum_const, Nat.mul_zero]
  rw [e1, Digraph.sum_comm F]
  apply congrArg
  apply List.map_congr_left
  intro t _
  rw [Digraph.card_eq_sum]
  apply congrArg
  apply List.map_congr_left
  intro r _
  show (if (r ∈ st.dom ∧ G.Reaches r t) then 1 else 0) = _
  exact (ind_congr _ _ Iff.rfl)

theorem U_sub {G : Digraph n} {st : State n} {r t : Fin n} (h : r ∈ U G st t) : U G st r ⊆ U G st t := by
  intro r' hr'
  exact ⟨hr'.1, hr'.2.trans h.2⟩

/-- The set `T m` of vertices reached by at least `m` roots. -/
@[expose] def T (G : Digraph n) (st : State n) (m : Nat) : VSet n := VSet.ofPred fun t => m ≤ acount G st t

theorem key {G : Digraph n} {st : State n} (hI : Inv G st) (m : Nat) (hm : ∃ t, m ≤ acount G st t) :
    (T G st m).card + m ≤ n + 1 := by
  obtain ⟨t1, ht1⟩ := hm
  obtain ⟨j, ⟨t0, hj1, hj2⟩, hmin'⟩ := exists_min (fun j => ∃ t, m ≤ j ∧ acount G st t = j) (acount G st t1)
    ⟨t1, ht1, rfl⟩
  have hmin : ∀ t, m ≤ acount G st t → j ≤ acount G st t := fun t ht => hmin' _ ⟨t, ht, rfl⟩
  let U0 := U G st t0
  let W : VSet n := U0 \ T G st m
  have hU0 : U0.card = j := hj2
  -- at most one root of U0 lies in T m
  have claim1 : ∀ r r', r ∈ U0 → r' ∈ U0 → m ≤ acount G st r → m ≤ acount G st r' → r = r' := by
    intro r r' hr hr' hmr hmr'
    have eq_of : ∀ s, s ∈ U0 → m ≤ acount G st s → U0 ⊆ U G st s := by
      intro s hs hms
      have h1 : U G st s ⊆ U0 := U_sub hs
      have h2 : j ≤ acount G st s := hmin s hms
      have h3 : acount G st s ≤ j := by
        rw [← hU0]
        exact VSet.card_mono h1
      exact eq_of_subset_card_le h1 (by unfold acount at h2 h3; omega)
    have a1 : r' ∈ U G st r := eq_of r hr hmr r' hr'
    have a2 : r ∈ U G st r' := eq_of r' hr' hmr' r hr
    have hs : G.SameSCC r r' := Or.inr ⟨a2.2, a1.2⟩
    have hf := (hI.find_same r r').2 hs
    rw [(hI.dom_iff r).1 a2.1, (hI.dom_iff r').1 a1.1] at hf
    exact hf
  have claim2 : U0.card ≤ W.card + 1 := by
    by_cases hex2 : ∃ r0, r0 ∈ U0 ∧ m ≤ acount G st r0
    · obtain ⟨r0, hr0, hmr0⟩ := hex2
      rw [Digraph.card_eq_sum U0]
      calc _ ≤ ((List.finRange n).map fun v => (if v ∈ W then 1 else 0) + (if v = r0 then 1 else 0)).sum := by
            apply Digraph.sum_le
            intro v _
            by_cases hv : v ∈ U0
            · by_cases hmv : m ≤ acount G st v
              · have : v = r0 := claim1 v r0 hv hr0 hmv hmr0
                rw [if_pos hv, if_pos this]
                omega
              · have hvW : v ∈ W := VSet.mem_sdiff.2 ⟨hv, hmv⟩
                rw [if_pos hv, if_pos hvW]
                omega
            · rw [if_neg hv]; exact Nat.zero_le _
        _ = W.card + 1 := by
            rw [Digraph.sum_add, ← Digraph.card_eq_sum W,
              sum_single r0 1 _ (List.nodup_finRange n), if_pos (List.mem_finRange _)]
    · have : U0 ⊆ W := by
        intro r hr
        refine VSet.mem_sdiff.2 ⟨hr, fun hh => hex2 ⟨r, hr, hh⟩⟩
      have := VSet.card_mono this
      omega
  have claim3 : (T G st m).card + W.card ≤ n :=
    card_add_le _ _ (fun v hv hvW => (VSet.mem_sdiff.1 hvW).2 hv)
  omega

theorem acount_le {G : Digraph n} {st : State n} (t : Fin n) : acount G st t ≤ n := VSet.card_le _

theorem tri_sum (N : Nat) : ∀ m, m ≤ N + 1 → 2 * ((List.range m).map fun j => N - j).sum + m * m = m * (2 * N + 1) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have s1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    have s2 : (m + 1) * (2 * N + 1) = m * (2 * N + 1) + (2 * N + 1) := by rw [Nat.add_mul, Nat.one_mul]
    omega

theorem acount_eq_card {G : Digraph n} {st : State n} (t : Fin n) :
    acount G st t = (VSet.ofPred fun j : Fin n => 0 ≤ j.val ∧ j.val < acount G st t).card := by
  rw [Halves.card_interval]
  have := acount_le (G := G) (st := st) t
  omega

theorem T_card_le {G : Digraph n} {st : State n} (hI : Inv G st) (j : Fin n) :
    (T G st (j.val + 1)).card ≤ n - j.val := by
  by_cases h : ∃ t, j.val + 1 ≤ acount G st t
  · have := key hI (j.val + 1) h
    omega
  · have : T G st (j.val + 1) = ∅ := VSet.ext fun t => ⟨fun ht => absurd ⟨t, ht⟩ h, fun ht => ht.elim⟩
    rw [this, Halves.card_empty'']
    exact Nat.zero_le _

/-- **COR-20 / E16.** The reach sets of the roots store at most `n (n + 1) / 2` entries in total. -/
theorem reachStorage_le_tri {G : Digraph n} {st : State n} (hI : Inv G st) :
    2 * reachStorage st ≤ n * (n + 1) := by
  rw [reachStorage_eq hI]
  let F : Fin n → Fin n → Nat := fun t j => if (0 ≤ j.val ∧ j.val < acount G st t) then 1 else 0
  have e1 : ((List.finRange n).map fun t => acount G st t).sum =
      ((List.finRange n).map fun t => ((List.finRange n).map fun j => F t j).sum).sum := by
    apply congrArg
    apply List.map_congr_left
    intro t _
    have h0 := acount_eq_card (G := G) (st := st) t
    rw [Digraph.card_eq_sum] at h0
    refine h0.trans ?_
    apply congrArg
    apply List.map_congr_left
    intro j _
    exact ind_congr _ _ Iff.rfl
  rw [e1, Digraph.sum_comm F]
  have e2 : ∀ j ∈ List.finRange n, ((List.finRange n).map fun t => F t j).sum ≤ n - j.val := by
    intro j _
    have h1 := T_card_le hI j
    have : ((List.finRange n).map fun t => F t j).sum = (T G st (j.val + 1)).card := by
      rw [Digraph.card_eq_sum]
      apply congrArg
      apply List.map_congr_left
      intro t _
      show (if (0 ≤ j.val ∧ j.val < acount G st t) then 1 else 0) = if t ∈ T G st (j.val + 1) then 1 else 0
      apply ind_congr
      show _ ↔ j.val + 1 ≤ acount G st t
      omega
    omega
  have e3 := Digraph.sum_le _ _ _ e2
  have e4 : ((List.finRange n).map fun j : Fin n => n - j.val).sum = ((List.range n).map fun j => n - j).sum := by
    rw [← Halves.finRange_val n, List.map_map]
    rfl
  have e5 := tri_sum n n (Nat.le_succ n)
  rw [← e4] at e5
  have : n * (2 * n + 1) = n * (n + 1) + n * n := by
    have h2 : n * (2 * n) = 2 * (n * n) := Nat.mul_left_comm n 2 n
    rw [Nat.mul_add, Nat.mul_one, h2, Nat.mul_add, Nat.mul_one]
    omega
  omega

/-! ### Extremal families -/

theorem all_dom {G : Digraph n} {st : State n} (hI : Inv G st) (hid : ∀ u, st.find u = u) (r : Fin n) : r ∈ st.dom :=
  (hI.dom_iff r).2 (hid r)

/-- If mutual reachability forces equality, every vertex is a root. -/
theorem find_id_of_antisymm {G : Digraph n} {st : State n} (hI : Inv G st)
    (h : ∀ u w, G.Reaches u w → G.Reaches w u → u = w) (u : Fin n) : st.find u = u := by
  rcases hI.find_sameSCC u with e | ⟨p, q⟩
  · exact e.symm
  · exact (h _ _ q p)

theorem sumOver_all (A : VSet n) (f : Fin n → Nat) (hall : ∀ r, r ∈ A) : sumOver A f = ((List.finRange n).map f).sum := by
  unfold sumOver
  apply congrArg
  apply List.map_congr_left
  intro r _
  rw [if_pos (hall r)]

theorem range_ite_sum (f : Nat → Nat) (q : Nat) :
    ∀ k, ((List.range (q + k)).map fun j => if j < q then f j else 0).sum = ((List.range q).map f).sum := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [if_pos (List.mem_range.1 hj)]
  | succ k ih =>
    rw [← Nat.add_assoc, List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [if_neg (by omega)]
    simp

theorem fin_sum_range (g : Nat → Nat) (n : Nat) :
    ((List.finRange n).map fun r : Fin n => g r.val).sum = ((List.range n).map g).sum := by
  rw [← Halves.finRange_val n, List.map_map]
  rfl

/-- The sum over `Fin n` of `[r < q] * g r` equals the sum over `range q`. -/
theorem fin_ite_sum (g : Nat → Nat) (q n : Nat) (h : q ≤ n) :
    ((List.finRange n).map fun r : Fin n => if r.val < q then g r.val else 0).sum = ((List.range q).map g).sum := by
  have := range_ite_sum g q (n - q)
  rw [Nat.add_sub_cancel' h] at this
  rw [← this]
  exact fin_sum_range (fun j => if j < q then g j else 0) n

theorem tri2 (n : Nat) : 2 * ((List.range n).map fun j => n - (j + 1)).sum + n = n * n := by
  cases n with
  | zero => simp
  | succ k =>
    have h := tri_sum k (k + 1) (Nat.le_refl _)
    have e : ((List.range (k + 1)).map fun j => k + 1 - (j + 1)) = (List.range (k + 1)).map fun j => k - j := by
      apply List.map_congr_left
      intro j _
      omega
    rw [e]
    have s1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    have s2 : (k + 1) * (2 * k + 1) = k * (2 * k + 1) + (2 * k + 1) := by rw [Nat.add_mul, Nat.one_mul]
    have s3 : k * (2 * k + 1) = 2 * (k * k) + k := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm k 2 k]
    omega

theorem tri3 (n : Nat) : 2 * ((List.range n).map fun j => n - j).sum = n * (n + 1) := by
  have h := tri_sum n n (Nat.le_succ n)
  have s2 : n * (2 * n + 1) = 2 * (n * n) + n := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm n 2 n]
  have s3 : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The transitive tournament `u -> w` iff `u < w`. -/
@[expose] def tour (n : Nat) : Digraph n := fun u => VSet.ofPred fun w => u.val < w.val

theorem tour_reaches {n : Nat} {u w : Fin n} : (tour n).Reaches u w ↔ u.val < w.val := by
  constructor
  · intro p
    induction p with
    | edge e => exact e
    | @tail y z _ e ih =>
      have e' : y.val < z.val := e
      omega
  · intro h
    exact Digraph.Reaches.edge h

/-- **E16.** The transitive tournament stores exactly `n (n - 1) / 2` reach entries. -/
theorem tournament_storage {n : Nat} {st : State n} (hI : Inv (tour n) st) : 2 * reachStorage st + n = n * n := by
  have hid : ∀ u, st.find u = u := fun u =>
    find_id_of_antisymm hI (fun u w p q => by
      have := tour_reaches.1 p
      have := tour_reaches.1 q
      exact Fin.ext (by omega)) u
  have hdom : ∀ r, r ∈ st.dom := all_dom hI hid
  have hcard : ∀ r : Fin n, (st.reach r).card = n - (r.val + 1) := by
    intro r
    have e : st.reach r = VSet.ofPred (fun t : Fin n => r.val + 1 ≤ t.val ∧ t.val < n) := by
      apply VSet.ext
      intro t
      have := hI.reach_correct r t
      rw [hid r] at this
      rw [this, tour_reaches]
      have := t.isLt
      show _ ↔ r.val + 1 ≤ t.val ∧ t.val < n
      omega
    rw [e, Halves.card_interval]
    have := r.isLt
    omega
  unfold reachStorage
  rw [sumOver_all _ _ hdom, List.map_congr_left (fun r _ => hcard r), fin_sum_range (fun j => n - (j + 1)) n]
  exact tri2 n

/-- The total order with self-loops `u -> w` iff `u <= w`. -/
@[expose] def ordr (n : Nat) : Digraph n := fun u => VSet.ofPred fun w => u.val ≤ w.val

theorem ordr_reaches {n : Nat} {u w : Fin n} : (ordr n).Reaches u w ↔ u.val ≤ w.val := by
  constructor
  · intro p
    induction p with
    | edge e => exact e
    | @tail y z _ e ih =>
      have e' : y.val ≤ z.val := e
      omega
  · intro h
    exact Digraph.Reaches.edge h

/-- **E16.** The total order with self-loops stores exactly `n (n + 1) / 2` entries: the bound `reachStorage_le_tri` is
attained. -/
theorem order_storage {n : Nat} {st : State n} (hI : Inv (ordr n) st) : 2 * reachStorage st = n * (n + 1) := by
  have hid : ∀ u, st.find u = u := fun u =>
    find_id_of_antisymm hI (fun u w p q => by
      have := ordr_reaches.1 p
      have := ordr_reaches.1 q
      exact Fin.ext (by omega)) u
  have hdom : ∀ r, r ∈ st.dom := all_dom hI hid
  have hcard : ∀ r : Fin n, (st.reach r).card = n - r.val := by
    intro r
    have e : st.reach r = VSet.ofPred (fun t : Fin n => r.val ≤ t.val ∧ t.val < n) := by
      apply VSet.ext
      intro t
      have := hI.reach_correct r t
      rw [hid r] at this
      rw [this, ordr_reaches]
      have := t.isLt
      show _ ↔ r.val ≤ t.val ∧ t.val < n
      omega
    rw [e, Halves.card_interval]
    have := r.isLt
    omega
  unfold reachStorage
  rw [sumOver_all _ _ hdom, List.map_congr_left (fun r _ => hcard r), fin_sum_range (fun j => n - j) n]
  exact tri3 n

/-- The loopless graph on `q + 2` vertices: the transitive tournament plus the back edge `q + 1 -> q`. -/
@[expose] def lless (q : Nat) : Digraph (q + 2) := fun u =>
  VSet.ofPred fun w => u.val < w.val ∨ (u.val = q + 1 ∧ w.val = q)

theorem lless_loopless (q : Nat) (u : Fin (q + 2)) : ¬ (lless q).Edge u u := by
  intro e
  have e' : u.val < u.val ∨ (u.val = q + 1 ∧ u.val = q) := e
  omega

theorem lless_reaches {q : Nat} {u w : Fin (q + 2)} :
    (lless q).Reaches u w ↔ u.val < w.val ∨ (q ≤ u.val ∧ q ≤ w.val) := by
  constructor
  · intro p
    induction p with
    | edge e =>
      have e' : _ ∨ _ := e
      omega
    | @tail y z _ e ih =>
      have e' : y.val < z.val ∨ (y.val = q + 1 ∧ z.val = q) := e
      omega
  · intro h
    have e1 : (lless q).Edge (⟨q, by omega⟩ : Fin (q + 2)) ⟨q + 1, by omega⟩ := Or.inl (by simp)
    have e2 : (lless q).Edge (⟨q + 1, by omega⟩ : Fin (q + 2)) ⟨q, by omega⟩ := Or.inr ⟨rfl, rfl⟩
    by_cases hlt : u.val < w.val
    · exact Digraph.Reaches.edge (Or.inl hlt)
    · have h2 : q ≤ u.val ∧ q ≤ w.val := by omega
      have hu := u.isLt
      have hw := w.isLt
      by_cases hu1 : u.val = q
      · by_cases hw1 : w.val = q
        · have eu : u = ⟨q, by omega⟩ := Fin.ext hu1
          have ew : w = ⟨q, by omega⟩ := Fin.ext hw1
          rw [eu, ew]
          exact Digraph.Reaches.tail (Digraph.Reaches.edge e1) e2
        · omega
      · have hu2 : u.val = q + 1 := by omega
        by_cases hw1 : w.val = q
        · have eu : u = ⟨q + 1, by omega⟩ := Fin.ext hu2
          have ew : w = ⟨q, by omega⟩ := Fin.ext hw1
          rw [eu, ew]
          exact Digraph.Reaches.edge e2
        · have hw2 : w.val = q + 1 := by omega
          have eu : u = ⟨q + 1, by omega⟩ := Fin.ext hu2
          have ew : w = ⟨q + 1, by omega⟩ := Fin.ext hw2
          rw [eu, ew]
          exact Digraph.Reaches.tail (Digraph.Reaches.edge e2) e1

/-- **E16.** A loopless graph storing `n (n - 1) / 2 + 1` reach entries (the last two vertices form a 2-cycle), more than the
transitive tournament, for every `n = q + 2 >= 2`. -/
theorem lless_storage {q : Nat} {st : State (q + 2)} (hI : Inv (lless q) st) :
    2 * reachStorage st = (q + 2) * (q + 1) + 2 := by
  let qv : Fin (q + 2) := ⟨q, by omega⟩
  let rho : Fin (q + 2) := st.find qv
  have hqv : qv.val = q := rfl
  have hrho_f : st.find rho = rho := hI.root_idem _
  have hrho_ge : q ≤ rho.val := by
    rcases hI.find_sameSCC qv with e | ⟨p1, p2⟩
    · have := congrArg Fin.val e
      show q ≤ (st.find qv).val
      omega
    · have := lless_reaches.1 p1
      show q ≤ (st.find qv).val
      omega
  have hlow : ∀ u : Fin (q + 2), u.val < q → st.find u = u := by
    intro u hu
    rcases hI.find_sameSCC u with e | ⟨p1, p2⟩
    · exact e.symm
    · have a1 := lless_reaches.1 p1
      have a2 := lless_reaches.1 p2
      exact False.elim (by omega)
  have hhigh : ∀ u : Fin (q + 2), q ≤ u.val → st.find u = rho := by
    intro u hu
    apply (hI.find_same u qv).2
    exact Or.inr ⟨lless_reaches.2 (Or.inr ⟨hu, Nat.le_refl _⟩), lless_reaches.2 (Or.inr ⟨Nat.le_refl _, hu⟩)⟩
  let A : VSet (q + 2) := VSet.ofPred fun r => r.val < q
  have hdom : st.dom = A ∪ {rho} := by
    apply VSet.ext
    intro r
    rw [hI.dom_iff r]
    constructor
    · intro hr
      by_cases hlt : r.val < q
      · exact VSet.mem_union.2 (Or.inl hlt)
      · have := hhigh r (by omega)
        rw [hr] at this
        exact VSet.mem_union.2 (Or.inr (VSet.mem_singleton.2 this))
    · intro hr
      rcases VSet.mem_union.1 hr with h | h
      · exact hlow r h
      · have : r = rho := VSet.mem_singleton.1 h
        rw [this]
        exact hrho_f
  have hnot : rho ∉ A := fun h => by
    have h' : rho.val < q := h
    omega
  have hcard_low : ∀ r : Fin (q + 2), r.val < q → (st.reach r).card = (q + 2) - (r.val + 1) := by
    intro r hr
    have e : st.reach r = VSet.ofPred (fun t : Fin (q + 2) => r.val + 1 ≤ t.val ∧ t.val < q + 2) := by
      apply VSet.ext
      intro t
      have := hI.reach_correct r t
      rw [hlow r hr] at this
      rw [this, lless_reaches]
      have := t.isLt
      show _ ↔ r.val + 1 ≤ t.val ∧ t.val < q + 2
      omega
    rw [e, Halves.card_interval]
    have := r.isLt
    omega
  have hcard_rho : (st.reach rho).card = 2 := by
    have e : st.reach rho = VSet.ofPred (fun t : Fin (q + 2) => q ≤ t.val ∧ t.val < q + 2) := by
      apply VSet.ext
      intro t
      have := hI.reach_correct rho t
      rw [hrho_f] at this
      rw [this, lless_reaches]
      have := t.isLt
      show _ ↔ q ≤ t.val ∧ t.val < q + 2
      omega
    rw [e, Halves.card_interval]
    omega
  unfold reachStorage
  rw [hdom, sumOver_insert A rho _ hnot, hcard_rho]
  have hA : sumOver A (fun r => (st.reach r).card) = ((List.range q).map fun j => q + 1 - j).sum := by
    unfold sumOver
    have e : ∀ r ∈ List.finRange (q + 2), (if r ∈ A then (st.reach r).card else 0) =
        if r.val < q then (q + 2) - (r.val + 1) else 0 := by
      intro r _
      by_cases hr : r.val < q
      · rw [if_pos (show r ∈ A from hr), if_pos hr, hcard_low r hr]
      · rw [if_neg (show r ∉ A from hr), if_neg hr]
    rw [List.map_congr_left e, fin_ite_sum (fun j => q + 2 - (j + 1)) q (q + 2) (by omega)]
    apply congrArg
    apply List.map_congr_left
    intro j _
    omega
  rw [hA]
  have h := tri_sum (q + 1) q (by omega)
  have s1 : q * (2 * (q + 1) + 1) = 2 * (q * q) + 3 * q := by
    have h2 : q * (2 * q) = 2 * (q * q) := Nat.mul_left_comm q 2 q
    simp only [Nat.mul_add, Nat.mul_one, h2]
    omega
  have s2 : (q + 2) * (q + 1) = q * q + 3 * q + 2 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  omega

/-- **E16.** For every `n >= 2` the transitive tournament is not the storage maximizer: a loopless graph (a 2-cycle at the end)
stores one more entry. -/
theorem tournament_not_maximizer {q : Nat} {st st' : State (q + 2)} (hI : Inv (tour (q + 2)) st)
    (hI' : Inv (lless q) st') : reachStorage st < reachStorage st' := by
  have h1 := tournament_storage hI
  have h2 := lless_storage hI'
  have s2 : (q + 2) * (q + 1) = q * q + 3 * q + 2 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have s3 : (q + 2) * (q + 2) = q * q + 4 * q + 4 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  omega

/-- **COR-20 / REL-11.** The reachability information needs `O(n^2)` space. -/
theorem reachStorage_le_sq (st : State n) : reachStorage st ≤ n * n :=
  sumOver_le_const st.dom (fun r => (st.reach r).card) n (fun r => VSet.card_le _)

/-- The union of a finite family of sets. -/
@[expose] def unionList (L : List (VSet n)) : VSet n := VSet.ofPred fun v => ∃ s, s ∈ L ∧ v ∈ s

/-- **COR-25.** Subtracting the union of the sets `S_i` from `A` is the same as subtracting the union of the `A ∩ S_i`. -/
theorem diff_unionList_eq (A : VSet n) (L : List (VSet n)) :
    A \ unionList L = A \ unionList (L.map fun s => A ∩ s) := by
  apply VSet.ext
  intro v
  simp only [VSet.mem_sdiff, unionList, VSet.mem_ofPred]
  constructor
  · rintro ⟨hA, hn⟩
    refine ⟨hA, ?_⟩
    rintro ⟨s', hs', hv⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
    exact hn ⟨s, hs, (VSet.mem_inter.1 hv).2⟩
  · rintro ⟨hA, hn⟩
    refine ⟨hA, ?_⟩
    rintro ⟨s, hs, hv⟩
    exact hn ⟨A ∩ s, List.mem_map.2 ⟨s, hs, rfl⟩, VSet.mem_inter.2 ⟨hA, hv⟩⟩

end Space

end Complexity

end

end SccReach
