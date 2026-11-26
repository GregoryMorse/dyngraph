module

public import SccReach.Proof.RankUF
public import SccReach.Proof.Ackermann
public import SccReach.Proof.AmortSums

/-! X11: the amortized analysis of union by rank with path compression (Tarjan 1975; Cormen, Leiserson, Rivest and Stein,
section 21.4), for the repaired union-find `RUF` of X05.

The potential of a node `w` of a structure `u` on `n` vertices, with `alpha = Ack.alpha n`, is
* `alpha * rank w` if `w` is a root or has rank `0`;
* `alpha * rank w - D (rank w) (rank (parent w))` otherwise (`D = level * rank + iter`, see `Ackermann.lean`);
and `Phi u` is the sum over all nodes. The theorems:

* `find_amortized`: a find (path compression) that visits `s` nodes satisfies `s + Phi u' <= Phi u + (alpha n + 2)`;
* `union_pot`: `union` raises the potential by at most `alpha n`;
* `reset_pot`: `reset` (the `unmerge` of whole classes) does not raise it;
* `Run.total_cost`: for every run of finds, unions (each with its two finds) and resets from the initial structure, the number
  of nodes visited is at most `(3 * alpha n + 5)` times the number of find and union operations plus the sizes of the resets.

Together with `Ack.alpha_of_le_2047` (`alpha n <= 3` for `n <= 2047`; `alpha` is at most `4` for any `n` that fits in memory)
this is the corrected statement of the paper's union-find claim (COR-8). -/

namespace SccReach

public section

open Classical

namespace UnionFind

namespace RUF

open Ack Amort

variable {n : Nat} {u : RUF n}

theorem reach_next {p : Fin n → Fin n} {w r : Fin n} (hne : w ≠ r) (h : Reach p w r) : Reach p (p w) r := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact absurd hk hne
  | succ k => exact ⟨k, hk⟩

theorem Good.rk_lt_n (h : Good u) (w : Fin n) : u.rk w < n := by
  have hrs := h.wf.root_spec w
  have h1 := h.rank_reach_le hrs.1
  have h2 := h.size _ hrs.2
  have h3 : (cls u.p (root u.p w)).card ≤ n := VSet.card_le _
  have h4 : u.rk (root u.p w) < 2 ^ u.rk (root u.p w) := Nat.lt_two_pow_self
  omega

/-- The path of `v`: the nodes `iter p k v` are linearly ordered by reachability. -/
theorem path_order {p : Fin n → Fin n} {v w w' : Fin n} (h : Reach p v w) (h' : Reach p v w') :
    Reach p w w' ∨ Reach p w' w := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  rcases Nat.le_total a b with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact Or.inl ⟨d, by rw [← hb, iter_add, ha]⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact Or.inr ⟨d, by rw [← ha, iter_add, hb]⟩

theorem Good.root_of_path (h : Good u) {v w : Fin n} (hT : Reach u.p v w) : root u.p w = root u.p v := by
  have hrs := h.wf.root_spec w
  exact (root_eq (hT.trans hrs.1) hrs.2).symm

/-! ### The potential -/

/-- The potential of a node. -/
noncomputable def phi (u : RUF n) (w : Fin n) : Nat :=
  if u.p w = w ∨ u.rk w = 0 then alpha n * u.rk w else alpha n * u.rk w - D (u.rk w) (u.rk (u.p w))

/-- The potential of a structure. -/
noncomputable def Phi (u : RUF n) : Nat := sumF (phi u)

theorem phi_nonroot {w : Fin n} (hw : u.p w ≠ w) (hr : u.rk w ≠ 0) :
    phi u w = alpha n * u.rk w - D (u.rk w) (u.rk (u.p w)) := by
  unfold phi
  rw [if_neg (by rintro (h | h) <;> contradiction)]

theorem phi_root {w : Fin n} (hw : u.p w = w) : phi u w = alpha n * u.rk w := by
  unfold phi
  rw [if_pos (Or.inl hw)]

theorem phi_rk0 {w : Fin n} (hr : u.rk w = 0) : phi u w = 0 := by
  unfold phi
  rw [if_pos (Or.inr hr), hr]
  simp

theorem phi_init (n : Nat) : Phi (init n) = 0 := by
  have : ∀ w, phi (init n) w = 0 := fun w => phi_rk0 rfl
  unfold Phi sumF
  have h : (List.finRange n).map (phi (init n)) = (List.finRange n).map (fun _ => 0) := by
    apply List.map_congr_left
    intro w _
    exact this w
  rw [h]
  generalize List.finRange n = U
  induction U with
  | nil => rfl
  | cons a U ih => simp [List.sum_cons, ih]

/-! ### Path compression -/

theorem compress_p (u : RUF n) (v w : Fin n) :
    (u.compress v).p w = if Reach u.p v w then root u.p v else u.p w := rfl

theorem compress_rk (u : RUF n) (v w : Fin n) : (u.compress v).rk w = u.rk w := rfl

theorem phi_compress_le (h : Good u) (v w : Fin n) : phi (u.compress v) w ≤ phi u w := by
  by_cases hT : Reach u.p v w
  · by_cases hw : u.p w = w
    · have hρ : root u.p v = w := root_eq hT hw
      have : (u.compress v).p w = w := by rw [compress_p, if_pos hT, hρ]
      rw [phi_root this, phi_root hw, compress_rk]
      exact Nat.le_refl _
    · have hρfix : u.p (root u.p v) = root u.p v := (h.wf.root_spec v).2
      have hρne : root u.p v ≠ w := fun e => hw (by rw [← e]; exact hρfix)
      have hp' : (u.compress v).p w = root u.p v := by rw [compress_p, if_pos hT]
      by_cases hr0 : u.rk w = 0
      · rw [phi_rk0 (by rw [compress_rk]; exact hr0), phi_rk0 hr0]
        exact Nat.le_refl _
      · have hpw : (u.compress v).p w ≠ w := by rw [hp']; exact hρne
        rw [phi_nonroot hpw (by rw [compress_rk]; exact hr0), phi_nonroot hw hr0, hp']
        simp only [compress_rk]
        have hrp : u.rk w < u.rk (u.p w) := h.rank_lt w hw
        have hrt : Reach u.p w (root u.p v) := by
          have := (h.wf.root_spec w).1
          rwa [h.root_of_path hT] at this
        have hle : u.rk (u.p w) ≤ u.rk (root u.p v) :=
          h.rank_reach_le (reach_next (fun e => hρne e.symm) hrt)
        have := D_mono (Nat.pos_of_ne_zero hr0) hrp hle
        omega
  · have hp' : (u.compress v).p w = u.p w := by rw [compress_p, if_neg hT]
    unfold phi
    rw [hp', compress_rk]
    exact Nat.le_refl _

/-- A node with a proper non-root ancestor of the same level loses at least one unit of potential. -/
def Gd (u : RUF n) (v w : Fin n) : Prop :=
  Reach u.p v w ∧ u.p w ≠ w ∧ 1 ≤ u.rk w ∧
    ∃ y, Reach u.p (u.p w) y ∧ u.p y ≠ y ∧ level (u.rk w) (u.rk (u.p w)) = level (u.rk y) (u.rk (u.p y))

theorem phi_compress_lt (h : Good u) (v w : Fin n) (hg : Gd u v w) : phi (u.compress v) w + 1 ≤ phi u w := by
  obtain ⟨hT, hw, hr, y, hy, hyn, hlev⟩ := hg
  have hρfix : u.p (root u.p v) = root u.p v := (h.wf.root_spec v).2
  have hρne : root u.p v ≠ w := fun e => hw (by rw [← e]; exact hρfix)
  have hp' : (u.compress v).p w = root u.p v := by rw [compress_p, if_pos hT]
  have hr0 : u.rk w ≠ 0 := by omega
  have hpw : (u.compress v).p w ≠ w := by rw [hp']; exact hρne
  rw [phi_nonroot hpw (by rw [compress_rk]; exact hr0), phi_nonroot hw hr0, hp']
  simp only [compress_rk]
  have hrp : u.rk w < u.rk (u.p w) := h.rank_lt w hw
  have hTy : Reach u.p v y := hT.trans ((Reach.step u.p w).trans hy)
  have hyρ : Reach u.p y (root u.p v) := by
    have := (h.wf.root_spec y).1
    rwa [h.root_of_path hTy] at this
  have hyne : y ≠ root u.p v := fun e => hyn (by rw [e]; exact hρfix)
  have hpyρ : Reach u.p (u.p y) (root u.p v) := reach_next hyne hyρ
  have hrr : u.rk (u.p y) ≤ u.rk (root u.p v) := h.rank_reach_le hpyρ
  have hry : u.rk (u.p w) ≤ u.rk y := h.rank_reach_le hy
  have hyp : u.rk y < u.rk (u.p y) := h.rank_lt y hyn
  have hkey := D_key (Nat.pos_of_ne_zero hr0) hrp hry hyp hlev hrr
  have hle := D_le (n := n) (Nat.pos_of_ne_zero hr0) (show u.rk w < u.rk (root u.p v) by omega)
    (h.rk_lt_n (root u.p v))
  omega

/-- The tag that separates the nodes without a proper ancestor of the same level. -/
noncomputable def tagOf (u : RUF n) (w : Fin n) : Nat :=
  if u.p w = w then alpha n else if u.rk w = 0 then alpha n + 1 else level (u.rk w) (u.rk (u.p w))

theorem bad_tag_lt (h : Good u) {v w : Fin n} (hT : Reach u.p v w) (hg : ¬ Gd u v w) : tagOf u w < alpha n + 2 := by
  unfold tagOf
  by_cases hw : u.p w = w
  · rw [if_pos hw]; omega
  · rw [if_neg hw]
    by_cases hr0 : u.rk w = 0
    · rw [if_pos hr0]; omega
    · rw [if_neg hr0]
      have hrp : u.rk w < u.rk (u.p w) := h.rank_lt w hw
      have := level_lt_alpha (Nat.pos_of_ne_zero hr0) hrp (h.rk_lt_n (u.p w))
      omega

theorem bad_tag_inj (h : Good u) {v w w' : Fin n} (hT : Reach u.p v w) (hT' : Reach u.p v w')
    (hg : ¬ Gd u v w) (hg' : ¬ Gd u v w') (htag : tagOf u w = tagOf u w') : w = w' := by
  have hcat : ∀ x, ¬ Gd u v x → Reach u.p v x → u.p x ≠ x → u.rk x ≠ 0 → tagOf u x < alpha n := by
    intro x hgx hTx hx hr0
    unfold tagOf
    rw [if_neg hx, if_neg hr0]
    exact level_lt_alpha (Nat.pos_of_ne_zero hr0) (h.rank_lt x hx) (h.rk_lt_n (u.p x))
  by_cases hw : u.p w = w
  · by_cases hw' : u.p w' = w'
    · exact (root_eq hT hw).symm.trans (root_eq hT' hw')
    · exfalso
      unfold tagOf at htag
      rw [if_pos hw, if_neg hw'] at htag
      by_cases hr0 : u.rk w' = 0
      · rw [if_pos hr0] at htag; omega
      · have := hcat w' hg' hT' hw' hr0
        unfold tagOf at this
        rw [if_neg hw', if_neg hr0] at this
        rw [if_neg hr0] at htag
        omega
  · by_cases hw' : u.p w' = w'
    · exfalso
      unfold tagOf at htag
      rw [if_neg hw, if_pos hw'] at htag
      by_cases hr0 : u.rk w = 0
      · rw [if_pos hr0] at htag; omega
      · have := hcat w hg hT hw hr0
        unfold tagOf at this
        rw [if_neg hw, if_neg hr0] at this
        rw [if_neg hr0] at htag
        omega
    · by_cases hr0 : u.rk w = 0
      · by_cases hr0' : u.rk w' = 0
        · by_cases hee : w = w'
          · exact hee
          · exfalso
            rcases path_order hT hT' with hr | hr
            · have := h.rank_reach_lt hr hee; omega
            · have := h.rank_reach_lt hr (fun e => hee e.symm); omega
        · exfalso
          have := hcat w' hg' hT' hw' hr0'
          unfold tagOf at htag this
          rw [if_neg hw, if_neg hw', if_pos hr0, if_neg hr0'] at htag
          rw [if_neg hw', if_neg hr0'] at this
          omega
      · by_cases hr0' : u.rk w' = 0
        · exfalso
          have := hcat w hg hT hw hr0
          unfold tagOf at htag this
          rw [if_neg hw, if_neg hw', if_neg hr0, if_pos hr0'] at htag
          rw [if_neg hw, if_neg hr0] at this
          omega
        · by_cases hee : w = w'
          · exact hee
          · exfalso
            have hlev : level (u.rk w) (u.rk (u.p w)) = level (u.rk w') (u.rk (u.p w')) := by
              unfold tagOf at htag
              rw [if_neg hw, if_neg hw', if_neg hr0, if_neg hr0'] at htag
              exact htag
            rcases path_order hT hT' with hr | hr
            · apply hg
              exact ⟨hT, hw, Nat.pos_of_ne_zero hr0, w', reach_next hee hr, hw', hlev⟩
            · apply hg'
              exact ⟨hT', hw', Nat.pos_of_ne_zero hr0', w, reach_next (fun e => hee e.symm) hr, hw, hlev.symm⟩

/-- The number of nodes visited by `find v` (the nodes of the path from `v` to its root). -/
noncomputable def findCost (u : RUF n) (v : Fin n) : Nat := cntF (Reach u.p v)

/-- **A find visits at most `alpha n + 2` nodes more than its potential drop.** -/
theorem find_amortized (h : Good u) (v : Fin n) :
    findCost u v + Phi (u.compress v) ≤ Phi u + (alpha n + 2) := by
  have hsplit : cntF (Reach u.p v) = cntF (Gd u v) + cntF (fun w => Reach u.p v w ∧ ¬ Gd u v w) :=
    cntF_split (fun w hw => hw.1) (fun w => Iff.rfl)
  have hbad : cntF (fun w => Reach u.p v w ∧ ¬ Gd u v w) ≤ alpha n + 2 :=
    cntF_le_of_inj _ (tagOf u) (alpha n + 2) (fun w hw => bad_tag_lt h hw.1 hw.2)
      (fun w w' hw hw' ht => bad_tag_inj h hw.1 hw'.1 hw.2 hw'.2 ht)
  have hdrop : Phi (u.compress v) + cntF (Gd u v) ≤ Phi u := by
    unfold Phi cntF
    rw [← sumF_add]
    apply sumF_le
    intro w
    by_cases hg : Gd u v w
    · have := phi_compress_lt h v w hg
      simp [hg]
      omega
    · simp [hg]
      exact phi_compress_le h v w
  unfold findCost
  omega

/-! ### Union and reset -/

theorem phi_le_mul (u : RUF n) (w : Fin n) : phi u w ≤ alpha n * u.rk w := by
  unfold phi
  split
  · exact Nat.le_refl _
  · exact Nat.sub_le _ _

/-- Linking a root `C` under a root `R` (ranks of `R` possibly increased by one) raises the potential by at most `alpha n`. -/
theorem link_pot (h : Good u) {u' : RUF n} {C R : Fin n} (hC : u.p C = C) (hR : u.p R = R) (hne : C ≠ R)
    (hp : ∀ w, u'.p w = if w = C then R else u.p w)
    (hrk : ∀ w, u.rk w ≤ u'.rk w ∧ u'.rk w ≤ u.rk w + (if w = R then 1 else 0)) :
    Phi u' ≤ Phi u + alpha n := by
  have hpt : ∀ w, phi u' w ≤ phi u w + (if w = R then alpha n else 0) := by
    intro w
    by_cases hwC : w = C
    · subst hwC
      have e1 : u'.rk w = u.rk w := by
        have := hrk w
        rw [if_neg hne] at this
        omega
      have := phi_le_mul u' w
      rw [phi_root hC, e1] at *
      have h0 : (if w = R then alpha n else 0) = 0 := if_neg hne
      rw [h0]
      omega
    · by_cases hwR : w = R
      · subst hwR
        have := phi_le_mul u' w
        have h1 := (hrk w).2
        rw [if_pos rfl] at h1
        rw [phi_root hR, if_pos rfl]
        have h2 : alpha n * u'.rk w ≤ alpha n * (u.rk w + 1) := Nat.mul_le_mul_left _ h1
        have h3 : alpha n * (u.rk w + 1) = alpha n * u.rk w + alpha n := by rw [Nat.mul_add, Nat.mul_one]
        omega
      · have e0 : (if w = R then alpha n else 0) = 0 := if_neg hwR
        have hrw : u'.rk w = u.rk w := by
          have := hrk w
          rw [if_neg hwR] at this
          omega
        have hpw : u'.p w = u.p w := by rw [hp w, if_neg hwC]
        rw [e0]
        by_cases hw : u.p w = w
        · rw [phi_root (by rw [hpw]; exact hw), phi_root hw, hrw]
          omega
        · by_cases hr0 : u.rk w = 0
          · rw [phi_rk0 (by rw [hrw]; exact hr0), phi_rk0 hr0]
            omega
          · rw [phi_nonroot (by rw [hpw]; exact hw) (by rw [hrw]; exact hr0), phi_nonroot hw hr0, hpw, hrw]
            have hrp : u.rk w < u.rk (u.p w) := h.rank_lt w hw
            have := D_mono (Nat.pos_of_ne_zero hr0) hrp (hrk (u.p w)).1
            omega
  have hsum : sumF (phi u') ≤ sumF (fun w => phi u w + (if w = R then alpha n else 0)) := sumF_le hpt
  rw [sumF_add, sumF_single] at hsum
  exact hsum

/-- **Union raises the potential by at most `alpha n`.** -/
theorem union_pot (h : Good u) (a b : Fin n) : Phi (u.union a b) ≤ Phi u + alpha n := by
  have hra : u.p (root u.p a) = root u.p a := (h.wf.root_spec a).2
  have hrb : u.p (root u.p b) = root u.p b := (h.wf.root_spec b).2
  unfold RUF.union
  by_cases h0 : root u.p a = root u.p b
  · rw [if_pos h0]; exact Nat.le_add_right _ _
  · rw [if_neg h0]
    by_cases h1 : u.rk (root u.p a) < u.rk (root u.p b)
    · rw [if_pos h1]
      exact link_pot h hra hrb h0 (fun w => rfl) (fun w => ⟨Nat.le_refl _, Nat.le_add_right _ _⟩)
    · rw [if_neg h1]
      by_cases h2 : u.rk (root u.p b) < u.rk (root u.p a)
      · rw [if_pos h2]
        exact link_pot h hrb hra (fun e => h0 e.symm) (fun w => rfl) (fun w => ⟨Nat.le_refl _, Nat.le_add_right _ _⟩)
      · rw [if_neg h2]
        refine link_pot h hrb hra (fun e => h0 e.symm) (fun w => rfl) (fun w => ?_)
        by_cases hw : w = root u.p a
        · simp [hw]
        · simp [hw]

/-- **Reset of whole classes does not raise the potential.** -/
theorem reset_pot (h : Good u) {S : VSet n} (hS : Complete u.p S) : Phi (u.reset S) ≤ Phi u := by
  apply sumF_le
  intro w
  by_cases hw : w ∈ S
  · have e1 : (u.reset S).p w = w := by
      show (if w ∈ S then w else u.p w) = w
      rw [if_pos hw]
    have e2 : (u.reset S).rk w = 0 := by
      show (if w ∈ S then 0 else u.rk w) = 0
      rw [if_pos hw]
    rw [phi_rk0 e2]
    exact Nat.zero_le _
  · have hpw : u.p w ∉ S := by
      intro hin
      apply hw
      rw [hS w, ← h.wf.root_step w, ← hS (u.p w)]
      exact hin
    have e1 : (u.reset S).p w = u.p w := by
      show (if w ∈ S then w else u.p w) = u.p w
      rw [if_neg hw]
    have e2 : (u.reset S).rk w = u.rk w := by
      show (if w ∈ S then 0 else u.rk w) = u.rk w
      rw [if_neg hw]
    have e3 : (u.reset S).rk (u.p w) = u.rk (u.p w) := by
      show (if u.p w ∈ S then 0 else u.rk (u.p w)) = u.rk (u.p w)
      rw [if_neg hpw]
    unfold phi
    rw [e1, e2, e3]
    exact Nat.le_refl _

/-! ### Operations with their costs and the total bound -/

/-- `union a b` as the algorithm executes it: two finds (with compression), then the link. -/
noncomputable def unionC (u : RUF n) (a b : Fin n) : RUF n := ((u.compress a).compress b).union a b

/-- The nodes visited by the two finds, plus one for the link. -/
noncomputable def unionCost (u : RUF n) (a b : Fin n) : Nat := findCost u a + findCost (u.compress a) b + 1

theorem union_amortized (h : Good u) (a b : Fin n) :
    unionCost u a b + Phi (unionC u a b) ≤ Phi u + (3 * alpha n + 5) := by
  have h1 := find_amortized h a
  have h2 := find_amortized (compress_good h a) b
  have h3 := union_pot (compress_good (compress_good h a) b) a b
  unfold unionCost unionC
  omega

/-- The runs of the union-find: `Run u0 u c k r` says `u` is reached from `u0` by `k` finds and unions that visited `c` nodes in
total, and by resets of whole classes of total size `r`. -/
inductive Run (u0 : RUF n) : RUF n → Nat → Nat → Nat → Prop
  | nil : Run u0 u0 0 0 0
  | find {u : RUF n} {c k r : Nat} (v : Fin n) : Run u0 u c k r → Run u0 (u.compress v) (c + findCost u v) (k + 1) r
  | union {u : RUF n} {c k r : Nat} (a b : Fin n) : Run u0 u c k r →
      Run u0 (unionC u a b) (c + unionCost u a b) (k + 1) r
  | reset {u : RUF n} {c k r : Nat} (S : VSet n) : Run u0 u c k r → Complete u.p S →
      Run u0 (u.reset S) c k (r + cntF fun w => w ∈ S)

/-- **The amortized bound**: from a good structure, `c` nodes visited by `k` finds and unions end at a potential `Phi u` with
`c + Phi u <= Phi u0 + (3 alpha n + 5) k`. -/
theorem Run.bound {u0 u : RUF n} {c k r : Nat} (hr : Run u0 u c k r) (h0 : Good u0) :
    Good u ∧ c + Phi u ≤ Phi u0 + (3 * alpha n + 5) * k := by
  induction hr with
  | nil => exact ⟨h0, by simp⟩
  | find v _ ih =>
    obtain ⟨hg, hb⟩ := ih
    have := find_amortized hg v
    refine ⟨compress_good hg v, ?_⟩
    rw [Nat.mul_succ]
    omega
  | union a b _ ih =>
    obtain ⟨hg, hb⟩ := ih
    have := union_amortized hg a b
    refine ⟨union_good (compress_good (compress_good hg a) b) a b, ?_⟩
    rw [Nat.mul_succ]
    omega
  | reset S _ hS ih =>
    obtain ⟨hg, hb⟩ := ih
    have := reset_pot hg hS
    exact ⟨reset_good hg hS, by omega⟩

/-- **Union by rank with path compression: `O(m alpha(n))`** (the corrected form of COR-8). Starting from singletons, any run of
`m` finds and unions visits at most `(3 alpha n + 5) m` nodes in total (resets of whole classes cost their size, counted
separately). -/
theorem Run.total_cost {c k r : Nat} (hr : Run (init n) u c k r) : c ≤ (3 * alpha n + 5) * k := by
  have := (Run.bound hr (init_good n)).2
  rw [phi_init] at this
  omega

/-- The hypothesis of the bound is satisfiable: runs with any number of operations exist (for `n > 0`). -/
theorem Run.exists_ops (hn : 0 < n) : ∀ k : Nat, ∃ (u : RUF n) (c r : Nat), Run (init n) u c k r := by
  intro k
  induction k with
  | zero => exact ⟨init n, 0, 0, Run.nil⟩
  | succ k ih =>
    obtain ⟨u, c, r, h⟩ := ih
    exact ⟨u.compress ⟨0, hn⟩, _, r, Run.find ⟨0, hn⟩ h⟩

end RUF

end UnionFind

end

end SccReach
