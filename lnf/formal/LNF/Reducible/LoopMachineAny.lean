module

public import LNF.Reducible.LoopMachine

public section

/-! The worklist loop without a "good input" hypothesis (round M07, `irred:def:collapse`).

`LoopMachine` analysed the loop under `LGood` (no bad predecessor anywhere), which is what the reducible
specialization needs.  Havlak's procedure on irreducible input takes its bad branch, so here the loop is analysed in
full generality, in the non-raising mode (`strict = false`).  The closure is gated by `anc`
(`LStepA k x`: `k ≠ w`, `k` is the representative of a scanned predecessor of `x`, and `k` is a descendant of `w`);
a run always ends with

* `P` = the gated closure of the seeds,
* `N` (new `nonBackPreds[w]` entries) = the initial entries plus the representatives, outside the descendants of `w`,
  of scanned predecessors of members of `P`,
* `irr` = the initial flag or some member of `P` has a scanned predecessor whose representative is outside the
  descendants of `w`,

and a run exists when every member of the closure lies in a given finite list. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF Classical

universe u
variable {V : Type u}

section analysisAny
variable (scan : V → V → Prop) (f : V → V) (anc : V → Prop) (w : V) (sd : V → Prop)

/-- Gated closure step. -/
@[expose] def LStepA (k x : V) : Prop := k ≠ w ∧ ∃ z, scan x z ∧ f z = k ∧ anc k

@[expose] def LClosureA : V → Prop := PredClosure (LStepA scan f anc w) sd

structure LInvA (N0 : V → Prop) (i0 : Prop) (s : LS V) : Prop where
  seeds : ∀ k, sd k → s.P k
  inP : ∀ k, s.W k → s.P k
  sound : ∀ k, s.P k → LClosureA scan f anc w sd k
  closed : ∀ x, s.P x → ¬ s.W x → ∀ k, LStepA scan f anc w k x → s.P k
  nacc : ∀ k, s.N k ↔ N0 k ∨ ∃ x, s.P x ∧ ¬ s.W x ∧ ∃ z, scan x z ∧ f z = k ∧ ¬ anc k
  iacc : s.irr ↔ i0 ∨ ∃ x, s.P x ∧ ¬ s.W x ∧ ∃ z, scan x z ∧ ¬ anc (f z)

variable {scan f anc w sd}

theorem linvA_init : LInvA scan f anc w sd (fun _ => False) False ⟨sd, sd, fun _ => False, False⟩ := by
  refine ⟨fun _ h => h, fun _ h => h, fun k h => PredClosure.seed h, ?_, ?_, ?_⟩
  · intro x hp hnw
    exact absurd hp hnw
  · intro k
    constructor
    · intro h; exact absurd h id
    · rintro (h | ⟨x, hp, hnw, _⟩)
      · exact h
      · exact absurd hp hnw
  · constructor
    · intro h; exact absurd h id
    · rintro (h | ⟨x, hp, hnw, _⟩)
      · exact h
      · exact absurd hp hnw

/-- After a pop, the popped set is the old popped set plus `x`. -/
theorem lstep_popped {s : LS V} (inP : ∀ k, s.W k → s.P k) {x : V} (hx : s.W x) (y : V) :
    ((lstep scan f anc w s x).P y ∧ ¬ (lstep scan f anc w s x).W y) ↔ ((s.P y ∧ ¬ s.W y) ∨ y = x) := by
  constructor
  · rintro ⟨hy, hny⟩
    have oldP : s.P y := by
      rcases hy with hy | ⟨hne, z, hz, hf, ha⟩
      · exact hy
      · exact Classical.byContradiction (fun np => hny (Or.inr ⟨np, hne, z, hz, hf, ha⟩))
    by_cases same : y = x
    · exact Or.inr same
    · refine Or.inl ⟨oldP, fun hw => hny (Or.inl ⟨hw, same⟩)⟩
  · rintro (⟨hp, hnw⟩ | rfl)
    · refine ⟨Or.inl hp, ?_⟩
      rintro (⟨hw, _⟩ | ⟨np, _⟩)
      · exact hnw hw
      · exact np hp
    · refine ⟨Or.inl (inP y hx), ?_⟩
      rintro (⟨_, ne⟩ | ⟨np, _⟩)
      · exact ne rfl
      · exact np (inP y hx)

theorem lstep_invA {N0 : V → Prop} {i0 : Prop} {s : LS V} {x : V} (inv : LInvA scan f anc w sd N0 i0 s)
    (hx : s.W x) : LInvA scan f anc w sd N0 i0 (lstep scan f anc w s x) := by
  have xC : LClosureA scan f anc w sd x := inv.sound x (inv.inP x hx)
  have pop := lstep_popped (scan := scan) (f := f) (anc := anc) (w := w) inv.inP hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact Or.inl (inv.seeds k hk)
  · intro k hk
    rcases hk with ⟨hw, _⟩ | ⟨_, hne, z, hz, hf, ha⟩
    · exact Or.inl (inv.inP k hw)
    · exact Or.inr ⟨hne, z, hz, hf, ha⟩
  · intro k hk
    rcases hk with hk | ⟨hne, z, hz, hf, ha⟩
    · exact inv.sound k hk
    · exact PredClosure.pred ⟨hne, z, hz, hf, ha⟩ xC
  · intro y hy hny k hk
    rcases (pop y).mp ⟨hy, hny⟩ with ⟨hp, hnw⟩ | rfl
    · exact Or.inl (inv.closed y hp hnw k hk)
    · exact Or.inr hk
  · intro k
    show (s.N k ∨ ∃ z, scan x z ∧ f z = k ∧ ¬ anc k) ↔ _
    constructor
    · rintro (h | ⟨z, hz, hf, na⟩)
      · rcases (inv.nacc k).mp h with h0 | ⟨y, hy, hny, z, hz, hf, na⟩
        · exact Or.inl h0
        · exact Or.inr ⟨y, ((pop y).mpr (Or.inl ⟨hy, hny⟩)).1, ((pop y).mpr (Or.inl ⟨hy, hny⟩)).2, z, hz, hf, na⟩
      · exact Or.inr ⟨x, ((pop x).mpr (Or.inr rfl)).1, ((pop x).mpr (Or.inr rfl)).2, z, hz, hf, na⟩
    · rintro (h0 | ⟨y, hy, hny, z, hz, hf, na⟩)
      · exact Or.inl ((inv.nacc k).mpr (Or.inl h0))
      · rcases (pop y).mp ⟨hy, hny⟩ with ⟨hp, hnw⟩ | rfl
        · exact Or.inl ((inv.nacc k).mpr (Or.inr ⟨y, hp, hnw, z, hz, hf, na⟩))
        · exact Or.inr ⟨z, hz, hf, na⟩
  · show (s.irr ∨ ∃ z, scan x z ∧ ¬ anc (f z)) ↔ _
    constructor
    · rintro (h | ⟨z, hz, na⟩)
      · rcases inv.iacc.mp h with h0 | ⟨y, hy, hny, z, hz, na⟩
        · exact Or.inl h0
        · exact Or.inr ⟨y, ((pop y).mpr (Or.inl ⟨hy, hny⟩)).1, ((pop y).mpr (Or.inl ⟨hy, hny⟩)).2, z, hz, na⟩
      · exact Or.inr ⟨x, ((pop x).mpr (Or.inr rfl)).1, ((pop x).mpr (Or.inr rfl)).2, z, hz, na⟩
    · rintro (h0 | ⟨y, hy, hny, z, hz, na⟩)
      · exact Or.inl (inv.iacc.mpr (Or.inl h0))
      · rcases (pop y).mp ⟨hy, hny⟩ with ⟨hp, hnw⟩ | rfl
        · exact Or.inl (inv.iacc.mpr (Or.inr ⟨y, hp, hnw, z, hz, na⟩))
        · exact Or.inr ⟨z, hz, na⟩

/-- **The non-raising loop, in full generality**: every run ends with `P` the gated closure, `N` and `irr` as
described in the module docstring. -/
theorem loop_resultA {N0 : V → Prop} {i0 : Prop} {strict : Bool} (hs : strict = false) {s : LS V}
    {r : Option (LS V)} (run : Loop scan f anc w strict s r) :
    LInvA scan f anc w sd N0 i0 s → ∃ s', r = some s' ∧ (∀ k, s'.P k ↔ LClosureA scan f anc w sd k) ∧
      (∀ k, s'.N k ↔ N0 k ∨ ∃ x, LClosureA scan f anc w sd x ∧ ∃ z, scan x z ∧ f z = k ∧ ¬ anc k) ∧
      (s'.irr ↔ i0 ∨ ∃ x, LClosureA scan f anc w sd x ∧ ∃ z, scan x z ∧ ¬ anc (f z)) := by
  induction run with
  | @done s empty =>
    intro inv
    have pc : ∀ k, s.P k ↔ LClosureA scan f anc w sd k := fun k => by
      refine ⟨inv.sound k, fun hk => ?_⟩
      exact closure_least (P := s.P) inv.seeds
        (fun k x st px => inv.closed x px (empty x) k st) hk
    refine ⟨s, rfl, pc, fun k => ?_, ?_⟩
    · refine (inv.nacc k).trans ?_
      constructor
      · rintro (h | ⟨x, hp, _, z, hz, hf, na⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, (pc x).mp hp, z, hz, hf, na⟩
      · rintro (h | ⟨x, hc, z, hz, hf, na⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, (pc x).mpr hc, empty x, z, hz, hf, na⟩
    · refine inv.iacc.trans ?_
      constructor
      · rintro (h | ⟨x, hp, _, z, hz, na⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, (pc x).mp hp, z, hz, na⟩
      · rintro (h | ⟨x, hc, z, hz, na⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, (pc x).mpr hc, empty x, z, hz, na⟩
  | @raise s x hst _ _ =>
    intro _
    exact absurd hst (by simp [hs])
  | @pop s x r hx _ _ ih =>
    intro inv
    exact ih (lstep_invA inv hx)

/-- **A run exists** when every member of the gated closure lies in the finite list `vs`. -/
theorem loop_existsA {N0 : V → Prop} {i0 : Prop} {strict : Bool} (hs : strict = false) {vs : List V}
    (hv : ∀ k, LClosureA scan f anc w sd k → k ∈ vs) :
    ∀ (n : Nat) (s : LS V), LInvA scan f anc w sd N0 i0 s →
      (vs.filter (fun v => decide (¬ s.P v ∨ s.W v))).length ≤ n →
      ∃ s', Loop scan f anc w strict s (some s') := by
  intro n
  induction n with
  | zero =>
    intro s inv hm
    refine ⟨s, Loop.done (fun x hx => ?_)⟩
    have mem : x ∈ vs.filter (fun v => decide (¬ s.P v ∨ s.W v)) :=
      List.mem_filter.mpr ⟨hv x (inv.sound x (inv.inP x hx)), by simpa using Or.inr hx⟩
    have := List.length_pos_of_mem mem
    omega
  | succ n ih =>
    intro s inv hm
    by_cases hW : ∃ x, s.W x
    · obtain ⟨x, hx⟩ := hW
      have inv' := lstep_invA inv hx
      have xvs : x ∈ vs := hv x (inv.sound x (inv.inP x hx))
      have lt : (vs.filter (fun v => decide (¬ (lstep scan f anc w s x).P v ∨ (lstep scan f anc w s x).W v))).length <
          (vs.filter (fun v => decide (¬ s.P v ∨ s.W v))).length := by
        refine filter_len_lt (p := fun v => ¬ s.P v ∨ s.W v)
          (q := fun v => ¬ (lstep scan f anc w s x).P v ∨ (lstep scan f anc w s x).W v) (x := x) ?_ xvs
          (Or.inr hx) ?_
        · intro v hq
          show ¬ s.P v ∨ s.W v
          by_cases pv : s.P v
          · by_cases wv : s.W v
            · exact Or.inr wv
            · exfalso
              rcases hq with hq | hq
              · exact hq (Or.inl pv)
              · rcases hq with ⟨hw, _⟩ | ⟨np, _⟩
                · exact wv hw
                · exact np pv
          · exact Or.inl pv
        · intro hq
          rcases hq with hq | hq
          · exact hq (Or.inl (inv.inP x hx))
          · rcases hq with ⟨_, ne⟩ | ⟨np, _⟩
            · exact ne rfl
            · exact np (inv.inP x hx)
      obtain ⟨s', run⟩ := ih (lstep scan f anc w s x) inv' (by omega)
      exact ⟨s', Loop.pop hx (fun h => absurd h (by simp [hs])) run⟩
    · exact ⟨s, Loop.done (fun x hx => hW ⟨x, hx⟩)⟩

end analysisAny

end LNF.Reducible
