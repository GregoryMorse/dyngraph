module

public import LNF.Closure

public section

/-! The worklist loop of Tarjan's and Havlak's loop procedures (round M06, `red:inline:forest_agreement`).

Both procedures process one header `w`: they seed a worklist with the union-find representatives of the back-edge
predecessors of `w`, pop a representative `x`, scan its predecessors `z` (Tarjan: the non-back predecessors; Havlak:
the maintained set `nonBackPreds[x]`), map them to their representatives `f z = find z`, and enqueue every
representative that is a descendant of `w`, is not `w`, and has not been enqueued yet.  A representative that is not
a descendant of `w` makes Tarjan's procedure raise `Irreducible`, while Havlak's records the irreducible event
(`type[w] = IRREDUCIBLE`, `nonBackPreds[w].add(z')`) and continues.

`Loop` is that loop as a small-step relation in which **every pop order is allowed** (a Python `set.pop`).  The
single set `P` is Tarjan's `loopBody ∪ worklist` (the guard `z' ∉ loopBody ∧ z' ∉ worklist` is `z' ∉ P`) and
Havlak's `p`; `W` is the worklist, `N` collects the new entries of `nonBackPreds[w]`, `irr` the irreducible event.

Results: if no representative reachable from the seeds has a predecessor that is not a descendant of `w`
(`LGood`), then **every** run succeeds (`loop_result`), ends with `P` = the closure of the seeds under the
predecessor-representative step (`LClosure`), and leaves `N` and `irr` untouched; and a run exists
(`loop_exists`). -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF Classical

universe u
variable {V : Type u}

/-- The state of the loop: worklist, enqueued set, new `nonBackPreds[w]` entries, irreducible event. -/
structure LS (V : Type u) where
  W : V → Prop
  P : V → Prop
  N : V → Prop
  irr : Prop

/-- Pop `x`: scan its predecessors `z`, enqueue the new descendant representatives `f z ≠ w`. -/
@[expose] def lstep (scan : V → V → Prop) (f : V → V) (anc : V → Prop) (w : V) (s : LS V) (x : V) : LS V where
  W := fun k => (s.W k ∧ k ≠ x) ∨ (¬ s.P k ∧ k ≠ w ∧ ∃ z, scan x z ∧ f z = k ∧ anc k)
  P := fun k => s.P k ∨ (k ≠ w ∧ ∃ z, scan x z ∧ f z = k ∧ anc k)
  N := fun k => s.N k ∨ ∃ z, scan x z ∧ f z = k ∧ ¬ anc k
  irr := s.irr ∨ ∃ z, scan x z ∧ ¬ anc (f z)

/-- The loop, with `strict = true` for Tarjan (a non-descendant representative raises) and `strict = false` for
Havlak (it is recorded in `N`/`irr`).  Output `none` = raised. -/
inductive Loop (scan : V → V → Prop) (f : V → V) (anc : V → Prop) (w : V) (strict : Bool) :
    LS V → Option (LS V) → Prop where
  | done {s : LS V} : (∀ x, ¬ s.W x) → Loop scan f anc w strict s (some s)
  | raise {s : LS V} {x : V} : strict = true → s.W x → (∃ z, scan x z ∧ ¬ anc (f z)) →
      Loop scan f anc w strict s none
  | pop {s : LS V} {x : V} {r : Option (LS V)} : s.W x → (strict = true → ∀ z, scan x z → anc (f z)) →
      Loop scan f anc w strict (lstep scan f anc w s x) r → Loop scan f anc w strict s r

section analysis
variable (scan : V → V → Prop) (f : V → V) (anc : V → Prop) (w : V) (sd : V → Prop)

/-- The step of the closure: `k` is the representative of a scanned predecessor of `x`, `k ≠ w`. -/
@[expose] def LStep (k x : V) : Prop := k ≠ w ∧ ∃ z, scan x z ∧ f z = k

/-- The set a run must enqueue: the closure of the seeds under `LStep`. -/
@[expose] def LClosure : V → Prop := PredClosure (LStep scan f w) sd

/-- No enqueued representative has a scanned predecessor outside the descendants of `w`. -/
@[expose] def LGood : Prop := ∀ x, LClosure scan f w sd x → ∀ z, scan x z → anc (f z)

structure LInv (s : LS V) : Prop where
  seeds : ∀ k, sd k → s.P k
  inP : ∀ k, s.W k → s.P k
  sound : ∀ k, s.P k → LClosure scan f w sd k
  closed : ∀ x, s.P x → ¬ s.W x → ∀ k, LStep scan f w k x → s.P k

variable {scan f anc w sd}

theorem linv_init (N0 : V → Prop) (i0 : Prop) : LInv scan f w sd ⟨sd, sd, N0, i0⟩ := by
  refine ⟨fun _ h => h, fun _ h => h, fun k h => PredClosure.seed h, ?_⟩
  intro x hp hnw
  exact absurd hp hnw

theorem lstep_inv (good : LGood scan f anc w sd) {s : LS V} {x : V} (inv : LInv scan f w sd s)
    (hx : s.W x) : LInv scan f w sd (lstep scan f anc w s x) := by
  have xC : LClosure scan f w sd x := inv.sound x (inv.inP x hx)
  have ancOf : ∀ z, scan x z → anc (f z) := good x xC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    exact Or.inl (inv.seeds k hk)
  · intro k hk
    rcases hk with ⟨hw, _⟩ | ⟨_, hne, z, hz, hf, ha⟩
    · exact Or.inl (inv.inP k hw)
    · exact Or.inr ⟨hne, z, hz, hf, ha⟩
  · intro k hk
    rcases hk with hk | ⟨hne, z, hz, hf, _⟩
    · exact inv.sound k hk
    · exact PredClosure.pred ⟨hne, z, hz, hf⟩ xC
  · intro y hy hny k hk
    have oldP : s.P y := by
      rcases hy with hy | ⟨hne, z, hz, hf, ha⟩
      · exact hy
      · exact Classical.byContradiction (fun np => hny (Or.inr ⟨np, hne, z, hz, hf, ha⟩))
    have yx : s.W y → y = x := by
      intro hw
      exact Classical.byContradiction (fun ne => hny (Or.inl ⟨hw, ne⟩))
    by_cases same : y = x
    · subst same
      obtain ⟨hne, z, hz, hf⟩ := hk
      have a : anc k := hf ▸ ancOf z hz
      exact Or.inr ⟨hne, z, hz, hf, a⟩
    · have nw : ¬ s.W y := fun hw => same (yx hw)
      exact Or.inl (inv.closed y oldP nw k hk)

/-- **Every run succeeds and computes the closure**: when no enqueued representative has a bad predecessor, a run of
either mode ends with `P` equal to the closure of the seeds and with `N` and `irr` unchanged. -/
theorem loop_result (good : LGood scan f anc w sd) {strict : Bool} {s : LS V} {r : Option (LS V)}
    (run : Loop scan f anc w strict s r) :
    LInv scan f w sd s → ∃ s', r = some s' ∧ (∀ k, s'.P k ↔ LClosure scan f w sd k) ∧
      (∀ k, s'.N k ↔ s.N k) ∧ (s'.irr ↔ s.irr) := by
  induction run with
  | @done s empty =>
    intro inv
    refine ⟨s, rfl, fun k => ⟨inv.sound k, ?_⟩, fun _ => Iff.rfl, Iff.rfl⟩
    intro hk
    exact closure_least (P := s.P) inv.seeds
      (fun k x st px => inv.closed x px (empty x) k st) hk
  | @raise s x hs hx hz =>
    intro inv
    exfalso
    obtain ⟨z, hz, bad⟩ := hz
    exact bad (good _ (inv.sound x (inv.inP x hx)) z hz)
  | @pop s x r hx _ _ ih =>
    intro inv
    have xC : LClosure scan f w sd x := inv.sound x (inv.inP x hx)
    have ancOf : ∀ z, scan x z → anc (f z) := good x xC
    obtain ⟨s', e, p, n, i⟩ := ih (lstep_inv good inv hx)
    refine ⟨s', e, p, fun k => (n k).trans ?_, i.trans ?_⟩
    · show (s.N k ∨ ∃ z, scan x z ∧ f z = k ∧ ¬ anc k) ↔ s.N k
      constructor
      · rintro (h | ⟨z, hz, hf, na⟩)
        · exact h
        · exact absurd (hf ▸ ancOf z hz) na
      · exact Or.inl
    · show (s.irr ∨ ∃ z, scan x z ∧ ¬ anc (f z)) ↔ s.irr
      constructor
      · rintro (h | ⟨z, hz, na⟩)
        · exact h
        · exact absurd (ancOf z hz) na
      · exact Or.inl

theorem filter_len_lt {vs : List V} {p q : V → Prop} [DecidablePred p] [DecidablePred q] (sub : ∀ v, q v → p v) {x : V} (hx : x ∈ vs)
    (px : p x) (nq : ¬ q x) :
    (vs.filter (fun v => decide (q v))).length < (vs.filter (fun v => decide (p v))).length := by
  have hle : ∀ l : List V, (l.filter (fun v => decide (q v))).length ≤
      (l.filter (fun v => decide (p v))).length := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih2 =>
      by_cases hq : q b
      · have hp := sub b hq
        simp [hq, hp]
        omega
      · by_cases hp : p b
        · simp [hq, hp]
          omega
        · simp [hq, hp]
          omega
  induction vs with
  | nil => exact absurd hx List.not_mem_nil
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hl
    · have hp : p x := px
      simp only [List.filter_cons, hp, nq, decide_true, decide_false, if_true]
      have := hle l
      simp
      omega
    · have := ih hl
      by_cases hq : q a
      · have hp := sub a hq
        simp [hq, hp]
        omega
      · by_cases hp : p a
        · simp [hq, hp]
          omega
        · simp [hq, hp]
          omega

/-- **A run exists** (the loop terminates): over a finite list `vs` of all vertices, each pop moves one vertex from
"not yet popped" to "popped". -/
theorem loop_exists (good : LGood scan f anc w sd) {vs : List V} (hv : ∀ v, v ∈ vs) (strict : Bool) :
    ∀ (n : Nat) (s : LS V), LInv scan f w sd s →
      (vs.filter (fun v => decide (¬ s.P v ∨ s.W v))).length ≤ n →
      ∃ s', Loop scan f anc w strict s (some s') := by
  intro n
  induction n with
  | zero =>
    intro s _ hm
    refine ⟨s, Loop.done (fun x hx => ?_)⟩
    have mem : x ∈ vs.filter (fun v => decide (¬ s.P v ∨ s.W v)) :=
      List.mem_filter.mpr ⟨hv x, by simpa using Or.inr hx⟩
    have := List.length_pos_of_mem mem
    omega
  | succ n ih =>
    intro s inv hm
    by_cases hW : ∃ x, s.W x
    · obtain ⟨x, hx⟩ := hW
      have xC : LClosure scan f w sd x := inv.sound x (inv.inP x hx)
      have ancOf : ∀ z, scan x z → anc (f z) := good x xC
      have inv' := lstep_inv good inv hx
      have lt : (vs.filter (fun v => decide (¬ (lstep scan f anc w s x).P v ∨ (lstep scan f anc w s x).W v))).length <
          (vs.filter (fun v => decide (¬ s.P v ∨ s.W v))).length := by
        refine filter_len_lt (p := fun v => ¬ s.P v ∨ s.W v)
          (q := fun v => ¬ (lstep scan f anc w s x).P v ∨ (lstep scan f anc w s x).W v) (x := x) ?_ (hv x) (Or.inr hx) ?_
        · intro v hq
          show ¬ s.P v ∨ s.W v
          by_cases pv : s.P v
          · by_cases wv : s.W v
            · exact Or.inr wv
            · exfalso
              -- v is popped before (or is x with W' x impossible); then P' v ∧ ¬W' v holds, contradicting hq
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
      exact ⟨s', Loop.pop hx (fun _ => ancOf) run⟩
    · exact ⟨s, Loop.done (fun x hx => hW ⟨x, hx⟩)⟩

end analysis

end LNF.Reducible
