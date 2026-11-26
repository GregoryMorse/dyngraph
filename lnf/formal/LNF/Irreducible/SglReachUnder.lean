module

import LNF.Irreducible.SglConversion

public section

/-! The shared `reachUnder` worklist of direct SGL and of the Steensgaard-to-SGL converter
(`irred:inline:sgl_conversion`, part 2).

Both `sreedhar_gao_lee_loops` and `steensgaard_to_sgl` contain the same worklist loop

```
loopBody = {}
while worklist: y = worklist.pop(); loopBody.add(y)
  for z in pred[y] | clusterPreds(y):
    z' = rep(z)
    if isAncestor(header, z') and z' != header and z' not in loopBody and z' not in worklist:
      worklist.add(z')
```

and differ only in the representative map `rep` (union-find `lp.find` versus `findLoopParent` over the
Steensgaard parents) and in where the cluster predecessors come from.  This file defines the loop as a
nondeterministic program (the pop order is arbitrary, as for a Python set) and proves

* `ru_run_final`: any terminating run from `(S, ∅)` returns exactly `RUIn.Body`, the closure of `S`
  under the `step` relation, whatever pop order was used (the loop is a function of its inputs);
* `ru_run_exists`: on a finite vertex universe a terminating run exists;
* `Body_congr`: two instances with the same step relation produce the same body, so the direct SGL and the
  converter bodies agree as soon as their representative maps agree on the vertices the loop reads.

What remains open for `sgl_conversion` is the invariant that the two representative maps agree at every
level (including inside Steensgaard's irreducible regions), see the ledger row. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

/-- The data read by `reachUnder`: direct predecessors (`pred y z` : `z ∈ pred[y]`), cluster-member
predecessors (`ext y z`), the representative map and the DFS-ancestor test. -/
structure RUIn where
  pred : Nat → Nat → Prop
  ext : Nat → Nat → Prop
  rep : Nat → Nat
  anc : Nat → Nat → Prop

/-- One expansion of `y` under header `h`: a read vertex `z` whose representative is a proper descendant of
`h` in the DFS tree. -/
@[expose] def RUIn.step (R : RUIn) (h y z' : Nat) : Prop :=
  ∃ z, (R.pred y z ∨ R.ext y z) ∧ z' = R.rep z ∧ R.anc h z' ∧ z' ≠ h

/-- The specification: the closure of the seed set under `step`. -/
inductive RUIn.Body (R : RUIn) (h : Nat) (S : Nat → Prop) : Nat → Prop
  | init {y : Nat} : S y → RUIn.Body R h S y
  | step {y z : Nat} : RUIn.Body R h S y → R.step h y z → RUIn.Body R h S z

/-- One pop of the loop on the state (worklist `W`, body `B`). -/
@[expose] def RUIn.Move (R : RUIn) (h : Nat) (W B W' B' : Nat → Prop) : Prop :=
  ∃ y, W y ∧ (∀ v, B' v ↔ B v ∨ v = y) ∧
    ∀ v, W' v ↔ (W v ∧ v ≠ y) ∨ (R.step h y v ∧ ¬ B' v ∧ ¬ (W v ∧ v ≠ y))

/-- Runs of the loop (any number of pops). -/
inductive RUIn.Run (R : RUIn) (h : Nat) : (Nat → Prop) → (Nat → Prop) → (Nat → Prop) → (Nat → Prop) → Prop
  | refl (W B : Nat → Prop) : RUIn.Run R h W B W B
  | cons {W B W1 B1 W2 B2 : Nat → Prop} : RUIn.Move R h W B W1 B1 → RUIn.Run R h W1 B1 W2 B2 →
      RUIn.Run R h W B W2 B2

/-- The loop invariant. -/
structure RUIn.Inv (R : RUIn) (h : Nat) (S W B : Nat → Prop) : Prop where
  wb : ∀ v, W v → ¬ B v
  bodyB : ∀ v, B v → RUIn.Body R h S v
  bodyW : ∀ v, W v → RUIn.Body R h S v
  seed : ∀ v, S v → B v ∨ W v
  closed : ∀ y z, B y → R.step h y z → B z ∨ W z

theorem RUIn.inv_init (R : RUIn) (h : Nat) (S : Nat → Prop) :
    RUIn.Inv R h S S (fun _ => False) :=
  { wb := fun _ _ h => h
    bodyB := fun _ h => h.elim
    bodyW := fun _ hv => RUIn.Body.init hv
    seed := fun _ hv => Or.inr hv
    closed := fun _ _ h => h.elim }

theorem RUIn.inv_move (R : RUIn) (h : Nat) {S W B W' B' : Nat → Prop}
    (I : RUIn.Inv R h S W B) (m : RUIn.Move R h W B W' B') : RUIn.Inv R h S W' B' := by
  obtain ⟨y, wy, hB, hW⟩ := m
  have by_ : RUIn.Body R h S y := I.bodyW y wy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v wv bv
    rcases (hW v).1 wv with ⟨wv', ne⟩ | ⟨_, nb, _⟩
    · rcases (hB v).1 bv with b | e
      · exact I.wb v wv' b
      · exact ne e
    · exact nb bv
  · intro v bv
    rcases (hB v).1 bv with b | e
    · exact I.bodyB v b
    · rw [e]; exact by_
  · intro v wv
    rcases (hW v).1 wv with ⟨wv', _⟩ | ⟨st, _, _⟩
    · exact I.bodyW v wv'
    · exact RUIn.Body.step by_ st
  · intro v sv
    rcases I.seed v sv with b | w
    · exact Or.inl ((hB v).2 (Or.inl b))
    · by_cases e : v = y
      · exact Or.inl ((hB v).2 (Or.inr e))
      · exact Or.inr ((hW v).2 (Or.inl ⟨w, e⟩))
  · intro a z ba st
    rcases (hB a).1 ba with b | e
    · rcases I.closed a z b st with bz | wz
      · exact Or.inl ((hB z).2 (Or.inl bz))
      · by_cases ez : z = y
        · exact Or.inl ((hB z).2 (Or.inr ez))
        · exact Or.inr ((hW z).2 (Or.inl ⟨wz, ez⟩))
    · rw [e] at st
      by_cases bz : B' z
      · exact Or.inl bz
      · by_cases wz : W z ∧ z ≠ y
        · exact Or.inr ((hW z).2 (Or.inl wz))
        · exact Or.inr ((hW z).2 (Or.inr ⟨st, bz, wz⟩))

theorem RUIn.inv_run (R : RUIn) (h : Nat) {S W B W' B' : Nat → Prop}
    (I : RUIn.Inv R h S W B) (r : RUIn.Run R h W B W' B') : RUIn.Inv R h S W' B' := by
  induction r with
  | refl => exact I
  | cons m _ ih => exact ih (RUIn.inv_move R h I m)

/-- **Any terminating run of the `reachUnder` loop returns the closure of the seeds under `step`**,
whatever pop order it used. -/
theorem ru_run_final (R : RUIn) (h : Nat) {S B : Nat → Prop}
    (r : RUIn.Run R h S (fun _ => False) (fun _ => False) B) :
    ∀ v, B v ↔ RUIn.Body R h S v := by
  have I := RUIn.inv_run R h (RUIn.inv_init R h S) r
  intro v
  constructor
  · exact I.bodyB v
  · intro bv
    induction bv with
    | init s =>
      rcases I.seed _ s with b | w
      · exact b
      · exact w.elim
    | step _ st ih =>
      rcases I.closed _ _ ih st with b | w
      · exact b
      · exact w.elim

/-! ### Termination on a finite universe -/

/-- The number of elements of `U` not yet in `B`. -/
noncomputable def RUIn.cnt (B : Nat → Prop) : List Nat → Nat
  | [] => 0
  | a :: U => (if B a then 0 else 1) + RUIn.cnt B U

theorem RUIn.cnt_mono {B B' : Nat → Prop} (hs : ∀ v, B v → B' v) :
    ∀ U : List Nat, RUIn.cnt B' U ≤ RUIn.cnt B U := by
  intro U
  induction U with
  | nil => exact Nat.le_refl _
  | cons a U ih =>
    show (if B' a then 0 else 1) + RUIn.cnt B' U ≤ (if B a then 0 else 1) + RUIn.cnt B U
    by_cases ba : B a
    · have : B' a := hs a ba
      simp only [ba, this, ite_true]
      omega
    · by_cases ba' : B' a
      · simp only [ba, ba', ite_true, ite_false]; omega
      · simp only [ba, ba', ite_false]; omega

theorem RUIn.cnt_lt {B B' : Nat → Prop} (hs : ∀ v, B v → B' v) {y : Nat} (hy : ¬ B y) (hy' : B' y) :
    ∀ U : List Nat, y ∈ U → RUIn.cnt B' U < RUIn.cnt B U := by
  intro U
  induction U with
  | nil => intro h; cases h
  | cons a U ih =>
    intro mem
    show (if B' a then 0 else 1) + RUIn.cnt B' U < (if B a then 0 else 1) + RUIn.cnt B U
    by_cases ea : a = y
    · subst ea
      have := RUIn.cnt_mono hs U
      simp only [hy, hy', ite_true, ite_false]; omega
    · have mem' : y ∈ U := by
        rcases List.mem_cons.mp mem with e | e
        · exact absurd e.symm ea
        · exact e
      have h1 := ih mem'
      by_cases ba : B a
      · have : B' a := hs a ba
        simp only [ba, this, ite_true]; omega
      · by_cases ba' : B' a
        · simp only [ba, ba', ite_true, ite_false]; omega
        · simp only [ba, ba', ite_false]; omega

/-- **On a finite universe the loop terminates under every pop order**: from any state satisfying the
invariant whose body-reachable vertices lie in `U`, a run to the empty worklist exists. -/
theorem ru_run_exists (R : RUIn) (h : Nat) (S : Nat → Prop) (U : List Nat)
    (fin : ∀ v, RUIn.Body R h S v → v ∈ U) :
    ∀ k W B, RUIn.cnt B U ≤ k → RUIn.Inv R h S W B →
      ∃ B', RUIn.Run R h W B (fun _ => False) B' := by
  intro k
  induction k with
  | zero =>
    intro W B hk I
    refine ⟨B, ?_⟩
    have : ∀ v, ¬ W v := by
      intro v wv
      have vU := fin v (I.bodyW v wv)
      have := RUIn.cnt_lt (B := B) (B' := fun u => B u ∨ u = v) (fun _ b => Or.inl b)
        (I.wb v wv) (Or.inr rfl) U vU
      omega
    have e : W = fun _ => False := by
      funext v; exact propext ⟨fun w => this v w, fun f => f.elim⟩
    rw [e]
    exact RUIn.Run.refl _ _
  | succ k ih =>
    intro W B hk I
    by_cases ex : ∃ y, W y
    · obtain ⟨y, wy⟩ := ex
      let B1 : Nat → Prop := fun v => B v ∨ v = y
      let W1 : Nat → Prop := fun v => (W v ∧ v ≠ y) ∨ (R.step h y v ∧ ¬ B1 v ∧ ¬ (W v ∧ v ≠ y))
      have mv : RUIn.Move R h W B W1 B1 := ⟨y, wy, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
      have I1 := RUIn.inv_move R h I mv
      have yU := fin y (I.bodyW y wy)
      have lt := RUIn.cnt_lt (B := B) (B' := B1) (fun _ b => Or.inl b) (I.wb y wy) (Or.inr rfl) U yU
      obtain ⟨B2, r⟩ := ih W1 B1 (by omega) I1
      exact ⟨B2, RUIn.Run.cons mv r⟩
    · refine ⟨B, ?_⟩
      have e : W = fun _ => False := by
        funext v; exact propext ⟨fun w => ex ⟨v, w⟩, fun f => f.elim⟩
      rw [e]
      exact RUIn.Run.refl _ _

/-- A run from the initial state exists on a finite universe, and ends exactly at the closure. -/
theorem ru_program (R : RUIn) (h : Nat) (S : Nat → Prop) (U : List Nat)
    (fin : ∀ v, RUIn.Body R h S v → v ∈ U) :
    ∃ B, RUIn.Run R h S (fun _ => False) (fun _ => False) B ∧ ∀ v, B v ↔ RUIn.Body R h S v := by
  obtain ⟨B, r⟩ := ru_run_exists R h S U fin _ S (fun _ => False) (Nat.le_refl _) (RUIn.inv_init R h S)
  exact ⟨B, r, ru_run_final R h r⟩

/-! ### Dependence on the representative map only through the vertices read -/

theorem RUIn.step_congr {R R' : RUIn} (hp : ∀ y z, R.pred y z ↔ R'.pred y z)
    (he : ∀ y z, R.ext y z ↔ R'.ext y z) (hr : ∀ z, R.rep z = R'.rep z)
    (ha : ∀ h z, R.anc h z ↔ R'.anc h z) (h y z : Nat) : R.step h y z ↔ R'.step h y z := by
  constructor
  · rintro ⟨w, hw, e, a, n⟩
    exact ⟨w, by rcases hw with p | q; exact Or.inl ((hp _ _).1 p); exact Or.inr ((he _ _).1 q),
      by rw [← hr]; exact e, (ha _ _).1 a, n⟩
  · rintro ⟨w, hw, e, a, n⟩
    exact ⟨w, by rcases hw with p | q; exact Or.inl ((hp _ _).2 p); exact Or.inr ((he _ _).2 q),
      by rw [hr]; exact e, (ha _ _).2 a, n⟩

/-- **Two instances with the same step relation produce the same loop body**: the direct SGL and converter
loops agree wherever their representative maps and cluster predecessors agree on the vertices read. -/
theorem RUIn.Body_congr {R R' : RUIn} (h : Nat) (S : Nat → Prop)
    (hs : ∀ y z, R.step h y z ↔ R'.step h y z) :
    ∀ v, RUIn.Body R h S v ↔ RUIn.Body R' h S v := by
  have fwd : ∀ {R R' : RUIn}, (∀ y z, R.step h y z → R'.step h y z) →
      ∀ v, RUIn.Body R h S v → RUIn.Body R' h S v := by
    intro R R' hh v b
    induction b with
    | init s => exact RUIn.Body.init s
    | step _ st ih => exact RUIn.Body.step ih (hh _ _ st)
  intro v
  exact ⟨fwd (fun y z => (hs y z).1) v, fwd (fun y z => (hs y z).2) v⟩

/-- The body is monotone in the seed set. -/
theorem RUIn.Body_mono (R : RUIn) (h : Nat) {S S' : Nat → Prop} (hs : ∀ v, S v → S' v) :
    ∀ v, RUIn.Body R h S v → RUIn.Body R h S' v := by
  intro v b
  induction b with
  | init s => exact RUIn.Body.init (hs _ s)
  | step _ st ih => exact RUIn.Body.step ih st

/-- Every body element other than a seed is a proper DFS descendant of the header. -/
theorem RUIn.Body_anc (R : RUIn) (h : Nat) (S : Nat → Prop) :
    ∀ v, RUIn.Body R h S v → S v ∨ (R.anc h v ∧ v ≠ h) := by
  intro v b
  cases b with
  | init s => exact Or.inl s
  | step _ st =>
    obtain ⟨_, _, _, a, n⟩ := st
    exact Or.inr ⟨a, n⟩

end LNF.Irreducible
