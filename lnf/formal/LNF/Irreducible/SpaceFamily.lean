module

public import LNF.Irreducible.RecordSize
public import LNF.Irreducible.Localization

public section

/-! The tightness family of `prop:space` (`irred:inline:space_family`): `d` nested headers
`h_1..h_d`, an inner chain `v_1..v_k` inside all of them with back edges `v_k → h_i`, and `k`
external sources `s_1..s_k` on a later branch with all `k²` edges `s_i → v_j`.  Vertices are
numbered `0` (the root), `h_i = i`, `v_j = d + j`, `s_i = d + k + i`; the subtree of `h_ℓ` among the
numbered vertices is the interval `ℓ..d+k`.  The records of the family are exactly the triples
`(h_ℓ, v_j, s_i)`: `R = d·k²` on `n = d + 2k + 1` vertices and `m = Θ(k²)` edges. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- Edges of the family (parameters `d, k`). -/
@[expose] def fE (d k a b : Nat) : Prop :=
  (a = 0 ∧ b = 1) ∨ (1 ≤ a ∧ a < d ∧ b = a + 1) ∨ (a = d ∧ b = d + 1) ∨
  (d + 1 ≤ a ∧ a < d + k ∧ b = a + 1) ∨ (a = d + k ∧ 1 ≤ b ∧ b ≤ d) ∨
  (d + k < a ∧ a ≤ d + 2 * k ∧ d < b ∧ b ≤ d + k) ∨ (a = 0 ∧ b = d + k + 1) ∨
  (d + k + 1 ≤ a ∧ a < d + 2 * k ∧ b = a + 1)

/-- The subtree of `h_ℓ`. -/
@[expose] def fP (d k ℓ u : Nat) : Prop := ℓ ≤ u ∧ u ≤ d + k

/-- The inner chain reaches the last inner vertex inside the subtree of `h_ℓ`. -/
theorem fam_reach_last (d k ℓ : Nat) (hℓ : 1 ≤ ℓ) (hℓd : ℓ ≤ d) :
    ∀ n e, e + n = d + k → d < e → Reach (inside (fE d k) (fP d k ℓ)) e (d + k) := by
  intro n
  induction n with
  | zero => intro e h _; have : e = d + k := by omega
            subst this; exact Reach.refl
  | succ n ih =>
    intro e h hd
    have step : inside (fE d k) (fP d k ℓ) e (e + 1) := by
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)))
    exact reach_trans (reach_edge step) (ih (e + 1) (by omega) (by omega))

theorem fam_reach (d k ℓ e : Nat) (hℓ : 1 ≤ ℓ) (hℓd : ℓ ≤ d) (hd : d < e) (he : e ≤ d + k) :
    Reach (inside (fE d k) (fP d k ℓ)) e ℓ := by
  have a := fam_reach_last d k ℓ hℓ hℓd (d + k - e) e (by omega) hd
  have last : inside (fE d k) (fP d k ℓ) (d + k) ℓ :=
    ⟨⟨by omega, Nat.le_refl _⟩, ⟨Nat.le_refl _, by omega⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hℓ, hℓd⟩))))⟩
  exact Reach.tail a last

/-- **The record set of the family.** -/
theorem fam_records (d k ℓ e f : Nat) (hℓ : 1 ≤ ℓ) (hℓd : ℓ ≤ d) :
    Records (fE d k) (fP d k ℓ) ℓ f e ↔
      (d < e ∧ e ≤ d + k ∧ d + k < f ∧ f ≤ d + 2 * k) := by
  constructor
  · rintro ⟨⟨⟨pe1, pe2⟩, _⟩, ne, ed, nf⟩
    have nf' : f < ℓ ∨ d + k < f := by
      apply Classical.byContradiction
      intro c
      exact nf ⟨by omega, by omega⟩
    rcases ed with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact ⟨h3, h4, h1, h2⟩
    · omega
    · omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨by omega, h2⟩, fam_reach d k ℓ e hℓ hℓd h1 h2⟩, by omega, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, h1, h2⟩)))))
    · rintro ⟨a, b⟩; omega

/-! ### Counting -/

theorem countP_pairs_prod (A B : Nat → Bool) (L1 L2 : List Nat) :
    (L1.flatMap fun a => L2.map fun b => (a, b)).countP (fun p => A p.1 && B p.2) =
      L1.countP A * L2.countP B := by
  induction L1 with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_map]
    have : (List.countP ((fun p : Nat × Nat => A p.1 && B p.2) ∘ fun b => (a, b)) L2) =
        if A a = true then L2.countP B else 0 := by
      by_cases ha : A a = true
      · rw [if_pos ha]
        apply List.countP_congr
        intro b _; simp [ha]
      · rw [if_neg ha, List.countP_eq_zero]
        intro b _; simp [ha]
    rw [this, List.countP_cons]
    by_cases ha : A a = true
    · simp [ha, Nat.add_mul]; omega
    · simp [ha]

theorem countP_range_interval (lo hi : Nat) :
    ∀ N, (List.range N).countP (fun x => decide (lo < x ∧ x ≤ hi)) =
      min N (hi + 1) - min N (lo + 1) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : lo < N ∧ N ≤ hi
    · simp [h]; omega
    · simp [h]; omega

/-- Records of the family, counted over the numbered vertices. -/
noncomputable def famSize (d k : Nat) : Nat :=
  open Classical in
  ((List.range d).map fun i =>
    (pairs (List.range (d + 2 * k + 1))).countP
      (fun p => decide (Records (fE d k) (fP d k (i + 1)) (i + 1) p.2 p.1))).sum

theorem sum_map_const (c : Nat) : ∀ d, ((List.range d).map fun _ => c).sum = d * c := by
  intro d
  induction d with
  | zero => simp
  | succ d ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.succ_mul]

/-- **`R = d·k²`** for the family. -/
theorem famSize_eq (d k : Nat) : famSize d k = d * (k * k) := by
  classical
  unfold famSize
  have each : ∀ i ∈ List.range d,
      (pairs (List.range (d + 2 * k + 1))).countP
        (fun p => decide (Records (fE d k) (fP d k (i + 1)) (i + 1) p.2 p.1)) = k * k := by
    intro i hi
    have hid : i < d := List.mem_range.mp hi
    have eq : (pairs (List.range (d + 2 * k + 1))).countP
        (fun p => decide (Records (fE d k) (fP d k (i + 1)) (i + 1) p.2 p.1)) =
        (pairs (List.range (d + 2 * k + 1))).countP
          (fun p => decide (d < p.1 ∧ p.1 ≤ d + k) && decide (d + k < p.2 ∧ p.2 ≤ d + 2 * k)) := by
      apply List.countP_congr
      intro p _
      have := fam_records d k (i + 1) p.1 p.2 (by omega) (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h
        have := this.mp h
        exact ⟨⟨this.1, this.2.1⟩, this.2.2.1, this.2.2.2⟩
      · intro h
        exact this.mpr ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
    rw [eq]
    unfold pairs
    rw [countP_pairs_prod (fun x => decide (d < x ∧ x ≤ d + k))
      (fun x => decide (d + k < x ∧ x ≤ d + 2 * k))]
    rw [countP_range_interval d (d + k), countP_range_interval (d + k) (d + 2 * k)]
    have a1 : min (d + 2 * k + 1) (d + k + 1) - min (d + 2 * k + 1) (d + 1) = k := by omega
    have a2 : min (d + 2 * k + 1) (d + 2 * k + 1) - min (d + 2 * k + 1) (d + k + 1) = k := by omega
    rw [a1, a2]
  rw [List.map_congr_left each, sum_map_const]

end LNF.Irreducible
