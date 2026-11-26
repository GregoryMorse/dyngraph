module

public import SccReach.Proof.AddFix
public import SccReach.Complexity.InsertUpper

/-! Lower bounds for the insertion algorithm (R35; E04, A1-5, COR-6, COR-9, COR-19).

**The layered family** (`Ladder`, `n = 4k + 2`). A source `x = 0`, a target `y = 4k + 1` without edges, and `k` layers of two
2-cycles `{r, m}` (`r = 4l + 1 + 2s` odd, `m = r + 1`). The `m` of a layer points to the roots `r` of the layer below, and the
`m` of layer 0 to `x`. Inserting `(x, y)` makes the propagation visit the components above `x`; the printed test of line 17
compares the vertex `z = m` with the set of visited *roots*, so it never fails and a component is entered once for each path to
`x`: `2^(k+1) - 1` visits in a suitable (LIFO) run, exponential in `n` (`addEdgeLit_visits_exponential`). The corrected test
(`lp.find(z) not in V`) visits every root once (`AddRun.fixed_visits_le`, R22). -/

namespace SccReach

public section

open Classical

namespace Complexity

/-! ### A state from a canonical-representative function -/

/-- The state whose roots are given by `f`, with exact components and reachability. -/
@[expose] noncomputable def canonState {n : Nat} (G : Digraph n) (f : Fin n → Fin n) : State n where
  find := f
  dom := VSet.ofPred fun r => f r = r
  scc := fun r => G.sccOf r
  reach := fun r => VSet.ofPred fun w => G.Reaches r w

theorem canon_inv {n : Nat} (G : Digraph n) (f : Fin n → Fin n) (h1 : ∀ v w, f v = f w ↔ G.SameSCC v w)
    (h2 : ∀ v, G.SameSCC v (f v)) : Inv G (canonState G f) where
  root_idem := fun v => (h1 (f v) v).2 (Digraph.sameSCC_symm (h2 v))
  dom_iff := fun r => Iff.rfl
  find_same := h1
  scc_eq := fun r hr w => by
    change G.SameSCC r w ↔ f w = r
    change f r = r at hr
    rw [← h1 r w, hr]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  reach_eq := fun r hr w => by
    change G.Reaches r w ↔ ∃ v, f v = r ∧ G.Reaches v w
    change f r = r at hr
    constructor
    · intro p; exact ⟨r, hr, p⟩
    · rintro ⟨v, hv, p⟩
      have h : G.SameSCC v r := by
        have := h2 v
        rw [hv] at this
        exact this
      rw [Digraph.sameSCC_iff_mutualRefl] at h
      exact h.2.trans_reaches p

namespace Ladder

/-- Layer of a vertex value: `x` is layer 0, the roots and middles of layer `l` are in layer `l + 1`. -/
@[expose] def lv (u : Nat) : Nat := (u + 3) / 4

/-- The edges of the layered family on vertex values: the two-cycles inside a pair, from the middle of a layer to the roots of
the layer below (to `x` from layer 0). -/
@[expose] def edge (k u w : Nat) : Prop :=
  (1 ≤ u ∧ u ≤ 4 * k ∧ ((u % 2 = 1 ∧ w = u + 1) ∨ (u % 2 = 0 ∧ w + 1 = u))) ∨
  (2 ≤ u ∧ u ≤ 4 * k ∧ u % 2 = 0 ∧
    ((u ≤ 4 ∧ w = 0) ∨ (6 ≤ u ∧ (w + 3 = 4 * ((u - 2) / 4) ∨ w + 1 = 4 * ((u - 2) / 4)))))

@[expose] def graph (k : Nat) : Digraph (4 * k + 2) := fun u => VSet.ofPred fun w => edge k u.val w.val

theorem graph_edge (k : Nat) (u w : Fin (4 * k + 2)) : (graph k).Edge u w ↔ edge k u.val w.val := Iff.rfl

/-- A potential: either the layer decreases, or both vertices are in range and in the same pair. -/
@[expose] def rel (k u w : Nat) : Prop :=
  lv w < lv u ∨ (1 ≤ u ∧ u ≤ 4 * k ∧ 1 ≤ w ∧ w ≤ 4 * k ∧ (u - 1) / 2 = (w - 1) / 2)

theorem edge_rel {k u w : Nat} (h : edge k u w) : rel k u w := by
  unfold edge rel lv at *
  omega

theorem rel_trans {k u v w : Nat} (h1 : rel k u v) (h2 : rel k v w) : rel k u w := by
  unfold rel lv at *
  omega

theorem reaches_rel {k : Nat} {u w : Fin (4 * k + 2)} (p : (graph k).Reaches u w) : rel k u.val w.val := by
  induction p with
  | edge e => exact edge_rel e
  | tail _ e ih => exact rel_trans ih (edge_rel e)

/-- Strongly connected: equal, or in the same pair. -/
theorem sameSCC_iff {k : Nat} (u w : Fin (4 * k + 2)) :
    (graph k).SameSCC u w ↔
      u.val = w.val ∨ (1 ≤ u.val ∧ u.val ≤ 4 * k ∧ 1 ≤ w.val ∧ w.val ≤ 4 * k ∧ (u.val - 1) / 2 = (w.val - 1) / 2) := by
  constructor
  · rintro (h | ⟨p, q⟩)
    · exact Or.inl (congrArg Fin.val h)
    · have h1 := reaches_rel p
      have h2 := reaches_rel q
      unfold rel lv at h1 h2
      right
      omega
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · by_cases hv : u.val = w.val
      · exact Or.inl (Fin.ext hv)
      · have e1 : edge k u.val w.val := by unfold edge; omega
        have e2 : edge k w.val u.val := by unfold edge; omega
        exact Or.inr ⟨Digraph.Reaches.edge ((graph_edge k u w).2 e1), Digraph.Reaches.edge ((graph_edge k w u).2 e2)⟩

/-- The canonical root of a vertex value: the odd member of a pair. -/
@[expose] def froot (k u : Nat) : Nat := if 1 ≤ u ∧ u ≤ 4 * k then u - 1 + u % 2 else u

theorem froot_in {k u : Nat} (h : 1 ≤ u ∧ u ≤ 4 * k) : froot k u = u - 1 + u % 2 := by
  unfold froot; rw [if_pos h]

theorem froot_out {k u : Nat} (h : ¬ (1 ≤ u ∧ u ≤ 4 * k)) : froot k u = u := by
  unfold froot; rw [if_neg h]

theorem froot_le (k u : Nat) : froot k u ≤ u := by
  by_cases h : 1 ≤ u ∧ u ≤ 4 * k
  · rw [froot_in h]; omega
  · rw [froot_out h]; exact Nat.le_refl _

@[expose] def fr (k : Nat) (v : Fin (4 * k + 2)) : Fin (4 * k + 2) :=
  ⟨froot k v.val, Nat.lt_of_le_of_lt (froot_le k v.val) v.isLt⟩

theorem fr_val (k : Nat) (v : Fin (4 * k + 2)) : (fr k v).val = froot k v.val := rfl

theorem froot_eq_iff (k u w : Nat) :
    froot k u = froot k w ↔
      u = w ∨ (1 ≤ u ∧ u ≤ 4 * k ∧ 1 ≤ w ∧ w ≤ 4 * k ∧ (u - 1) / 2 = (w - 1) / 2) := by
  by_cases hu : 1 ≤ u ∧ u ≤ 4 * k <;> by_cases hw : 1 ≤ w ∧ w ≤ 4 * k
  · rw [froot_in hu, froot_in hw]; omega
  · rw [froot_in hu, froot_out hw]; omega
  · rw [froot_out hu, froot_in hw]; omega
  · rw [froot_out hu, froot_out hw]; omega

theorem fr_iff {k : Nat} (v w : Fin (4 * k + 2)) : fr k v = fr k w ↔ (graph k).SameSCC v w := by
  rw [sameSCC_iff, Fin.ext_iff, fr_val, fr_val, froot_eq_iff]

theorem sameSCC_fr {k : Nat} (v : Fin (4 * k + 2)) : (graph k).SameSCC v (fr k v) := by
  rw [sameSCC_iff, fr_val]
  by_cases h : 1 ≤ v.val ∧ v.val ≤ 4 * k
  · rw [froot_in h]
    right
    omega
  · rw [froot_out h]
    left
    rfl

theorem inv_graph (k : Nat) : Inv (graph k) (canonState (graph k) (fr k)) :=
  canon_inv _ _ fr_iff sameSCC_fr


theorem card_empty' {n : Nat} : (∅ : VSet n).card = 0 := by
  have : (List.finRange n).filter (fun v => decide (v ∈ (∅ : VSet n))) = [] := by
    apply List.filter_eq_nil_iff.2
    intro a _ h
    exact VSet.mem_empty.1 (of_decide_eq_true h)
  unfold VSet.card VSet.cnt
  rw [this]
  rfl

theorem card_pos_of_mem' {n : Nat} {A : VSet n} {v : Fin n} (hv : v ∈ A) : 0 < A.card := by
  have := VSet.card_lt_of_ssubset (A := (∅ : VSet n)) (B := A)
    (fun a (h : a ∈ (∅ : VSet n)) => False.elim (VSet.mem_empty.1 h)) hv (fun h => VSet.mem_empty.1 h)
  rw [card_empty'] at this
  exact this

/-! ### Reasoning about the propagation loop of the printed Algorithm 1 -/

/-- A prefix of a propagation loop: the sequence of `t` visits from `(P, V)` to `(P', V')`. -/
inductive Pre {n : Nat} (var : Variant) (G : Digraph n) (st0 : State n) :
    VSet n → VSet n → Nat → VSet n → VSet n → Prop
  | nil {P V : VSet n} : Pre var G st0 P V 0 P V
  | cons {P V P' V' : VSet n} {v : Fin n} {t : Nat} : v ∈ P →
      Pre var G st0 ((P \ {v}) ∪ newPreds var G st0 (V ∪ {v}) v) (V ∪ {v}) t P' V' → Pre var G st0 P V (t + 1) P' V'

theorem Pre.trans {n : Nat} {var : Variant} {G : Digraph n} {st0 : State n} {P V P' V' P'' V'' : VSet n} {t t' : Nat}
    (h : Pre var G st0 P V t P' V') (h' : Pre var G st0 P' V' t' P'' V'') : Pre var G st0 P V (t + t') P'' V'' := by
  induction h with
  | nil => rw [Nat.zero_add]; exact h'
  | cons hv _ ih => rw [Nat.add_right_comm]; exact Pre.cons hv (ih h')

theorem Pre.cons' {n : Nat} {var : Variant} {G : Digraph n} {st0 : State n} {P V P' V' P1 : VSet n} {v : Fin n} {t : Nat}
    (hv : v ∈ P) (h1 : P1 = (P \ {v}) ∪ newPreds var G st0 (V ∪ {v}) v)
    (h : Pre var G st0 P1 (V ∪ {v}) t P' V') : Pre var G st0 P V (t + 1) P' V' := by
  subst h1
  exact Pre.cons hv h

/-- A prefix that empties the pending set is a complete run with that many visits. -/
theorem Pre.run {n : Nat} {var : Variant} {G : Digraph n} {st0 : State n} {R : VSet n} {P V P' V' : VSet n} {t : Nat}
    (h : Pre var G st0 P V t P' V') (hP' : ∀ v, v ∉ P') :
    ∀ st : State n, st.scc = st0.scc → st.find = st0.find →
      ∃ st2 c, PropRun var G R st P V st2 c ∧ c.visits = t := by
  induction h with
  | nil =>
    intro st _ _
    exact ⟨st, 0, PropRun.done hP', rfl⟩
  | @cons P V P' V' v t hv _ ih =>
    intro st hs hf
    have hnew : newPreds var G st (V ∪ {v}) v = newPreds var G st0 (V ∪ {v}) v := by
      unfold newPreds
      rw [hs, hf]
    obtain ⟨st2, c, hrun, hc⟩ := ih hP' (st.setReach v (st.reach v ∪ R)) hs hf
    rw [← hnew] at hrun
    exact ⟨st2, _, PropRun.step hv hrun, by show c.visits + 1 = t + 1; rw [hc]⟩

theorem PropRun.union_eq {n : Nat} {var : Variant} {G : Digraph n} {R : VSet n} {st st2 : State n} {P V : VSet n} {c : Cost}
    (h : PropRun var G R st P V st2 c) : c.union = c.visits * R.card := by
  induction h with
  | done _ =>
    show 0 = 0 * R.card
    rw [Nat.zero_mul]
  | @step st' st2' P' V' v c' hv _ ih =>
    show c'.union + R.card = (c'.visits + 1) * R.card
    rw [ih, Nat.add_mul, Nat.one_mul]

/-! ### The family -/

variable (k : Nat)

/-- The source of the inserted edge. -/
@[expose] def xv : Fin (4 * k + 2) := ⟨0, by omega⟩

/-- The target of the inserted edge. -/
@[expose] def yv : Fin (4 * k + 2) := ⟨4 * k + 1, by omega⟩

/-- The graph after the insertion. -/
@[expose] def graph1 : Digraph (4 * k + 2) := (graph k).insertEdge (xv k) (yv k)

/-- The state before the insertion. -/
@[expose] noncomputable def st0 : State (4 * k + 2) := canonState (graph k) (fr k)

/-- The roots entered by the propagation after visiting `v`: the roots of the next layer. -/
@[expose] def chd (k v r : Nat) : Prop := r % 2 = 1 ∧ 1 ≤ r ∧ r ≤ 4 * k ∧ lv r = lv v + 1

theorem not_reaches_y {u w : Fin (4 * k + 2)} (p : (graph k).Reaches u w) : u.val ≠ 4 * k + 1 := by
  induction p with
  | edge e =>
    intro h
    have e' : edge k _ _ := e
    unfold edge at e'
    omega
  | tail _ _ ih => exact ih

theorem chd_iff (k v r : Nat) : chd k v r ↔ lv v < k ∧ (r = 4 * lv v + 1 ∨ r = 4 * lv v + 3) := by
  unfold chd lv
  omega

theorem root_cases {k u : Nat} (h : froot k u = u) (hu : u < 4 * k + 2) :
    u = 0 ∨ u = 4 * k + 1 ∨ (u % 2 = 1 ∧ 1 ≤ u ∧ u ≤ 4 * k) := by
  by_cases hr : 1 ≤ u ∧ u ≤ 4 * k
  · rw [froot_in hr] at h
    right; right
    omega
  · omega

theorem froot_odd {k u : Nat} (h1 : u % 2 = 1) (h2 : 1 ≤ u) (h3 : u ≤ 4 * k) : froot k u = u := by
  rw [froot_in (And.intro h2 h3)]
  omega

theorem newPreds_char (W : VSet (4 * k + 2)) (hW : ∀ u, u ∈ W → fr k u = u) (v : Fin (4 * k + 2))
    (hv : fr k v = v) (hvy : v.val ≠ 4 * k + 1) (r : Fin (4 * k + 2)) :
    r ∈ newPreds Variant.literal (graph1 k) (st0 k) W v ↔ chd k v.val r.val := by
  have hI : Inv (graph k) (st0 k) := inv_graph k
  have hvd : v ∈ (st0 k).dom := hv
  have hscc : ∀ w, w ∈ (st0 k).scc v ↔ fr k w = v := fun w => hI.scc_eq v hvd w
  have hvv : froot k v.val = v.val := congrArg Fin.val hv
  constructor
  · rintro ⟨w, z, hw, hz, hzs, hzW, hr⟩
    have hw' : fr k w = v := (hscc w).1 hw
    have hzs' : ¬ fr k z = v := fun h => hzs ((hscc z).2 h)
    have hr' : fr k z = r := hr
    have hw'v : froot k w.val = v.val := congrArg Fin.val hw'
    have hzs'v : froot k z.val ≠ v.val := fun h => hzs' (Fin.ext h)
    have hr'v : froot k z.val = r.val := congrArg Fin.val hr'
    rcases (Digraph.edge_insertEdge (graph k) (xv k) (yv k) z w).1 hz with he | ⟨_, hwy⟩
    · have he' : edge k z.val w.val := he
      have hzr : 1 ≤ z.val ∧ z.val ≤ 4 * k := by unfold edge at he'; omega
      rw [froot_in hzr] at hr'v hzs'v
      by_cases hwr : 1 ≤ w.val ∧ w.val ≤ 4 * k
      · rw [froot_in hwr] at hw'v
        unfold edge at he'
        unfold chd lv
        omega
      · have hw0 : w.val = 0 := by unfold edge at he'; omega
        rw [froot_out hwr] at hw'v
        unfold edge at he'
        unfold chd lv
        omega
    · exfalso
      apply hvy
      have : v = fr k w := hw'.symm
      rw [this, hwy]
      show froot k (4 * k + 1) = 4 * k + 1
      exact froot_out (by omega)
  · intro hc
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
    obtain ⟨z, hz⟩ : ∃ z : Fin (4 * k + 2), z.val = r.val + 1 := ⟨⟨r.val + 1, by omega⟩, rfl⟩
    have hzr : 1 ≤ z.val ∧ z.val ≤ 4 * k := by omega
    have hfz : froot k z.val = r.val := by
      rw [froot_in hzr, hz]
      omega
    refine ⟨v, z, (hscc v).2 hv, ?_, ?_, ?_, ?_⟩
    · apply (Digraph.edge_insertEdge (graph k) (xv k) (yv k) z v).2
      left
      show edge k z.val v.val
      rcases root_cases hvv v.isLt with h0 | hy | ⟨ho, h1, h2⟩
      · unfold edge lv at *
        omega
      · exact absurd hy hvy
      · unfold edge lv at *
        omega
    · intro h
      have := (hscc z).1 h
      have h' : froot k z.val = v.val := congrArg Fin.val this
      unfold lv at hc4
      omega
    · intro h
      have := hW z h
      have h' : froot k z.val = z.val := congrArg Fin.val this
      omega
    · exact Fin.ext hfz

/-- The visit lemma: from a pending set whose members lie in layers at most that of `v`, visiting `v` and everything above it in
a last-in-first-out order takes `2^(d+1) - 1` visits (`d` layers above `v`), because every root of the layer above is entered
again from each of the two roots below it, and leaves the pending set as it was without `v`. -/
theorem visit : ∀ (d : Nat) (v : Fin (4 * k + 2)) (P V : VSet (4 * k + 2)), v ∈ P → fr k v = v → v.val ≠ 4 * k + 1 →
    lv v.val + d = k → (∀ u, u ∈ P → lv u.val ≤ lv v.val) → (∀ u, u ∈ V → fr k u = u) →
    ∃ V', (∀ u, u ∈ V' → fr k u = u) ∧ Pre Variant.literal (graph1 k) (st0 k) P V (2 ^ (d + 1) - 1) (P \ {v}) V' := by
  intro d
  induction d with
  | zero =>
    intro v P V hv hfv hvy hl hP hV
    have hW : ∀ u, u ∈ V ∪ {v} → fr k u = u := by
      intro u hu
      rcases VSet.mem_union.1 hu with h | h
      · exact hV u h
      · rw [VSet.mem_singleton.1 h]; exact hfv
    have e : (P \ {v}) ∪ newPreds Variant.literal (graph1 k) (st0 k) (V ∪ {v}) v = P \ {v} := by
      apply VSet.ext
      intro u
      constructor
      · intro hu
        rcases VSet.mem_union.1 hu with h | h
        · exact h
        · have := (newPreds_char k _ hW v hfv hvy u).1 h
          rw [chd_iff] at this
          omega
      · intro hu
        exact VSet.mem_union.2 (Or.inl hu)
    refine ⟨V ∪ {v}, hW, ?_⟩
    have h1 : 2 ^ (0 + 1) - 1 = 0 + 1 := by decide
    rw [h1]
    exact Pre.cons' hv e.symm Pre.nil
  | succ d ih =>
    intro v P V hv hfv hvy hl hP hV
    have hlt : lv v.val < k := by omega
    obtain ⟨c0, hc0⟩ : ∃ c : Fin (4 * k + 2), c.val = 4 * lv v.val + 1 := ⟨⟨4 * lv v.val + 1, by omega⟩, rfl⟩
    obtain ⟨c1, hc1⟩ : ∃ c : Fin (4 * k + 2), c.val = 4 * lv v.val + 3 := ⟨⟨4 * lv v.val + 3, by omega⟩, rfl⟩
    have hW : ∀ u, u ∈ V ∪ {v} → fr k u = u := by
      intro u hu
      rcases VSet.mem_union.1 hu with h | h
      · exact hV u h
      · rw [VSet.mem_singleton.1 h]; exact hfv
    have hf0 : fr k c0 = c0 := Fin.ext (by
      show froot k c0.val = c0.val
      exact froot_odd (by omega) (by omega) (by omega))
    have hf1 : fr k c1 = c1 := Fin.ext (by
      show froot k c1.val = c1.val
      exact froot_odd (by omega) (by omega) (by omega))
    have hnc0 : c0 ∉ P := fun h => by have := hP c0 h; unfold lv at *; omega
    have hnc1 : c1 ∉ P := fun h => by have := hP c1 h; unfold lv at *; omega
    have h01 : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; omega
    have hchd : (P \ {v}) ∪ newPreds Variant.literal (graph1 k) (st0 k) (V ∪ {v}) v =
        (P \ {v}) ∪ ({c0} ∪ {c1}) := by
      apply VSet.ext
      intro u
      constructor
      · intro hu
        rcases VSet.mem_union.1 hu with h | h
        · exact VSet.mem_union.2 (Or.inl h)
        · have := (newPreds_char k _ hW v hfv hvy u).1 h
          rw [chd_iff] at this
          refine VSet.mem_union.2 (Or.inr (VSet.mem_union.2 ?_))
          rcases this.2 with h2 | h2
          · exact Or.inl (VSet.mem_singleton.2 (Fin.ext (by omega)))
          · exact Or.inr (VSet.mem_singleton.2 (Fin.ext (by omega)))
      · intro hu
        rcases VSet.mem_union.1 hu with h | h
        · exact VSet.mem_union.2 (Or.inl h)
        · refine VSet.mem_union.2 (Or.inr ((newPreds_char k _ hW v hfv hvy u).2 ?_))
          rw [chd_iff]
          rcases VSet.mem_union.1 h with h2 | h2
          · have := congrArg Fin.val (VSet.mem_singleton.1 h2)
            exact ⟨hlt, Or.inl (by omega)⟩
          · have := congrArg Fin.val (VSet.mem_singleton.1 h2)
            exact ⟨hlt, Or.inr (by omega)⟩
    have hmem1 : c1 ∈ (P \ {v}) ∪ ({c0} ∪ {c1}) :=
      VSet.mem_union.2 (Or.inr (VSet.mem_union.2 (Or.inr (VSet.mem_singleton.2 rfl))))
    obtain ⟨V1, hV1, pre1⟩ := ih c1 ((P \ {v}) ∪ ({c0} ∪ {c1})) (V ∪ {v}) hmem1 hf1 (by omega)
      (by unfold lv at *; omega)
      (by
        intro u hu
        rcases VSet.mem_union.1 hu with h | h
        · have := hP u (VSet.mem_sdiff.1 h).1
          unfold lv at *
          omega
        · rcases VSet.mem_union.1 h with h2 | h2
          · have := congrArg Fin.val (VSet.mem_singleton.1 h2)
            unfold lv at *
            omega
          · have := congrArg Fin.val (VSet.mem_singleton.1 h2)
            unfold lv at *
            omega)
      hW
    have hmem0 : c0 ∈ ((P \ {v}) ∪ ({c0} ∪ {c1})) \ {c1} :=
      VSet.mem_sdiff.2 ⟨VSet.mem_union.2 (Or.inr (VSet.mem_union.2 (Or.inl (VSet.mem_singleton.2 rfl)))),
        fun h => h01 (VSet.mem_singleton.1 h)⟩
    obtain ⟨V2, hV2, pre2⟩ := ih c0 (((P \ {v}) ∪ ({c0} ∪ {c1})) \ {c1}) V1 hmem0 hf0 (by omega)
      (by unfold lv at *; omega)
      (by
        intro u hu
        have hu' := (VSet.mem_sdiff.1 hu).1
        rcases VSet.mem_union.1 hu' with h | h
        · have := hP u (VSet.mem_sdiff.1 h).1
          unfold lv at *
          omega
        · rcases VSet.mem_union.1 h with h2 | h2
          · have := congrArg Fin.val (VSet.mem_singleton.1 h2)
            unfold lv at *
            omega
          · exfalso
            exact (VSet.mem_sdiff.1 hu).2 h2)
      hV1
    have hfin : (((P \ {v}) ∪ ({c0} ∪ {c1})) \ {c1}) \ {c0} = P \ {v} := by
      apply VSet.ext
      intro u
      constructor
      · intro hu
        have hu1 := VSet.mem_sdiff.1 hu
        have hu2 := VSet.mem_sdiff.1 hu1.1
        rcases VSet.mem_union.1 hu2.1 with h | h
        · exact h
        · rcases VSet.mem_union.1 h with h2 | h2
          · exact absurd h2 hu1.2
          · exact absurd h2 hu2.2
      · intro hu
        have hu' := VSet.mem_sdiff.1 hu
        refine VSet.mem_sdiff.2 ⟨VSet.mem_sdiff.2 ⟨VSet.mem_union.2 (Or.inl hu), ?_⟩, ?_⟩
        · intro h
          have : u = c1 := VSet.mem_singleton.1 h
          exact hnc1 (this ▸ hu'.1)
        · intro h
          have : u = c0 := VSet.mem_singleton.1 h
          exact hnc0 (this ▸ hu'.1)
    refine ⟨V2, hV2, ?_⟩
    have hpow : 2 ^ (d + 1 + 1) - 1 = (2 ^ (d + 1) - 1 + (2 ^ (d + 1) - 1)) + 1 := by
      have h2 : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
      have h3 : 0 < 2 ^ (d + 1) := Nat.two_pow_pos _
      omega
    rw [hpow, ← hfin]
    exact Pre.cons' hv hchd.symm (Pre.trans pre1 pre2)

/-- **E04 / A1-5 / COR-6 (printed Algorithm 1).** For every `k` there is a state of the layered family on `n = 4k + 2` vertices,
valid for the graph without the edge `(x, y)`, from which the printed Algorithm 1 has a run on the insertion of `(x, y)` with
exactly `2^(k+1) - 1` visits, each of the `union`s of the seed charged once per visit. -/
theorem addEdgeLit_visits_exponential :
    ∃ (st2 : State (4 * k + 2)) (c : Cost), Inv (graph k) (st0 k) ∧
      AddRun Variant.literal (graph1 k) (xv k) (yv k) (st0 k) st2 c ∧ c.visits = 2 ^ (k + 1) - 1 ∧
      c.visits ≤ c.union := by
  have hI : Inv (graph k) (st0 k) := inv_graph k
  have hxy : xv k ≠ yv k := fun h => by have := congrArg Fin.val h; simp [xv, yv] at this
  have hfx : (st0 k).find (xv k) = xv k := Fin.ext (by
    show froot k 0 = 0
    exact froot_out (by omega))
  have hfy : (st0 k).find (yv k) = yv k := Fin.ext (by
    show froot k (4 * k + 1) = 4 * k + 1
    exact froot_out (by omega))
  have hne : (st0 k).find (xv k) ≠ (st0 k).find (yv k) := by rw [hfx, hfy]; exact hxy
  have hno : (st0 k).find (xv k) ∉ (st0 k).reach ((st0 k).find (yv k)) := by
    intro h
    rw [hfx, hfy] at h
    have hr : (graph k).Reaches (yv k) (xv k) := h
    exact not_reaches_y k hr rfl
  have hxr : fr k (xv k) = xv k := hfx
  have hl : lv (xv k).val + k = k := by show (0 + 3) / 4 + k = k; omega
  obtain ⟨V', _, pre⟩ := visit k k (xv k) {xv k} ∅ (VSet.mem_singleton.2 rfl) hxr (by show (0 : Nat) ≠ 4 * k + 1; omega) hl
    (fun u hu => by
      have := VSet.mem_singleton.1 hu
      subst this
      exact Nat.le_refl _)
    (fun u hu => (VSet.mem_empty.1 hu).elim)
  have hemp : ∀ v, v ∉ ({xv k} \ {xv k} : VSet (4 * k + 2)) := fun v hv =>
    (VSet.mem_sdiff.1 hv).2 (VSet.mem_singleton.2 (VSet.mem_singleton.1 (VSet.mem_sdiff.1 hv).1))
  obtain ⟨st2, c', hrun, hc'⟩ := Pre.run (R := (st0 k).reach ((st0 k).find (yv k)) ∪ {(st0 k).find (yv k)}) pre hemp
    (st0 k) rfl rfl
  have hrun' : PropRun Variant.literal (graph1 k) ((st0 k).reach ((st0 k).find (yv k)) ∪ {(st0 k).find (yv k)})
      (st0 k) {(st0 k).find (xv k)} ∅ st2 c' := by
    rw [hfx]
    exact hrun
  have hu := PropRun.union_eq hrun'
  have hRpos : 0 < ((st0 k).reach ((st0 k).find (yv k)) ∪ {(st0 k).find (yv k)}).card :=
    card_pos_of_mem' (v := (st0 k).find (yv k)) (VSet.mem_union.2 (Or.inr (VSet.mem_singleton.2 rfl)))
  refine ⟨st2, _, hI, AddRun.noMerge hxy hne hno hrun', ?_, ?_⟩
  · exact hc'
  · show c'.visits + 0 ≤ c'.union + _
    have : c'.visits ≤ c'.visits * ((st0 k).reach ((st0 k).find (yv k)) ∪ {(st0 k).find (yv k)}).card :=
      Nat.le_mul_of_pos_right _ hRpos
    omega

end Ladder

end Complexity

end

end SccReach
