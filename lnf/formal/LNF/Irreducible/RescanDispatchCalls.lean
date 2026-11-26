module

public import LNF.Irreducible.RescanDispatchBasics

public section

/-! L06 fourth pass: the real dispatch on the family, part 2 -- the calls.

`calls_one`: at stage `0`, in any dispatch state `m` that agrees with the pre-state records off header
`0`, the claim of vertex `1` issues exactly the list `rfCalls`: one call `(1, u_j)` per external read
of `1`.  The record-sourced groups of `1` contribute nothing (their sources lie in `T(0)`), and the
edges into `1` from `0` and `3` are a self-lift, a back edge or inside `T(0)`.  `calls_other`: every
other claimed vertex has no calls.  `runCalls_inv`: the calls write only at header `0`, so the
agreement is preserved. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### A list identity for filter-mapped groups -/

theorem fm_filter_map (v : Nat) (T : List Nat) (g : Nat → Option (Nat × (Nat × Nat)))
    (Q : Nat × (Nat × Nat) → Bool) (keep : Nat → Bool)
    (h : ∀ f ∈ T, (keep f = true ∧ ∃ p, g f = some p ∧ Q p = true ∧ p.2 = (f, v)) ∨
      (keep f = false ∧ ∀ p, g f = some p → Q p = false)) :
    ((T.filterMap g).filter Q).map (fun p => (p.2.2, p.2.1)) = (T.filter keep).map (fun f => (v, f)) := by
  induction T with
  | nil => rfl
  | cons f T ih =>
    have ih' := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rcases h f (List.mem_cons_self ..) with ⟨k, p, gp, qp, pe⟩ | ⟨k, qf⟩
    · rw [List.filterMap_cons_some gp, List.filter_cons_of_pos qp, List.map_cons, ih',
        List.filter_cons_of_pos k, List.map_cons]
      rw [pe]
    · rw [List.filter_cons_of_neg (by simp [k])]
      cases gp : g f with
      | none => rw [List.filterMap_cons_none gp]; exact ih'
      | some p =>
        rw [List.filterMap_cons_some gp, List.filter_cons_of_neg (by simp [qf p gp])]
        exact ih'

section
variable (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q)

include hP hQ in
theorem rf_anc0 (f : Nat) : (rJungle P Q hP hQ).Anc 0 f ↔ f ≤ 3 + Q := by
  rw [rf_anc_char P Q hP hQ]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
  · intro h; exact Or.inl ⟨rfl, h⟩

/-- The agreement of a dispatch state with the pre-state records off header `0`. -/
@[expose] def RInv (ms0 m : MState) : Prop := ∀ u e f, u ≠ 0 → (m.ent u e f ↔ ms0.ent u e f)

include hP hQ in
/-- Pre-state records exist only at vertex `1`, with `f = 2` and `e` a `t_i`. -/
theorem rec_pre (ms0 m : MState)
    (hent : ∀ k ∈ rverts P Q, ∀ e f, ms0.ent k e f ↔
      (e, f) ∈ (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).ent k)
    (inv : RInv ms0 m) (u : Nat) (hu : u ∈ rverts P Q) (u0 : u ≠ 0) (e f : Nat) (h : m.ent u e f) :
    u = 1 ∧ f = 2 ∧ 4 ≤ e ∧ e ≤ 3 + Q := by
  have a := (inv u e f u0).mp h
  have b := (hent u hu e f).mp a
  have c := (rf_ent P Q hP hQ false u hu (e, f)).mp b
  simp only [Bool.false_eq_true, false_and, or_false] at c
  omega

open Classical in
/-- The calls out of the group of `pred`. -/
@[expose] noncomputable def callsA (E : CollEnv) (head v : Nat) : List (Nat × Nat) :=
  (((E.pred v).filterMap fun xt =>
      if xt = v ∨ E.isBack xt v then none
      else
        let x' := if (some head : Option Nat) = none then xt else E.flhp xt (some head)
        if some x' ≠ some head then some (x', (xt, v)) else none).filter
    (fun p => decide (¬ E.anc head p.1))).map (fun p => (p.2.2, p.2.1))

open Classical in
/-- The calls out of the record groups. -/
@[expose] noncomputable def callsB (E : CollEnv) (head v : Nat) : List (Nat × Nat) :=
  (((E.recs v).flatMap fun zZ => zZ.2.filterMap fun xt =>
      if xt = zZ.1 ∨ E.isBack xt zZ.1 then none
      else
        let x' := if (some head : Option Nat) = none then xt else E.flhp xt (some head)
        if some x' ≠ some head then some (x', (xt, zZ.1)) else none).filter
    (fun p => decide (¬ E.anc head p.1))).map (fun p => (p.2.2, p.2.1))

open Classical in
theorem callsOf_split (E : CollEnv) (head v : Nat) :
    callsOf E head v = callsA E head v ++ callsB E head v := by
  unfold callsOf loopPredsActual callsA callsB
  simp only [List.flatMap_cons, List.filter_append, List.map_append]

open Classical in
theorem callsB_nil (E : CollEnv) (head v : Nat)
    (h : ∀ z Z, (z, Z) ∈ E.recs v → ∀ f ∈ Z, E.anc head (E.flhp f (some head))) :
    callsB E head v = [] := by
  unfold callsB
  have : (((E.recs v).flatMap fun zZ => zZ.2.filterMap fun xt =>
      if xt = zZ.1 ∨ E.isBack xt zZ.1 then none
      else
        let x' := if (some head : Option Nat) = none then xt else E.flhp xt (some head)
        if some x' ≠ some head then some (x', (xt, zZ.1)) else none).filter
      (fun p => decide (¬ E.anc head p.1))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_flatMap, List.mem_filterMap] at hp
    obtain ⟨⟨z, Z⟩, hz, xt, hxt, hp⟩ := hp
    simp only at hp
    split at hp
    · cases hp
    · simp only [ne_eq, Option.some.injEq, if_neg (show ¬ ((some head : Option Nat) = none) by simp)] at hp
      split at hp
      · rename_i hne
        simp only [Option.some.injEq] at hp
        subst hp
        simp [h z Z hz xt hxt]
      · cases hp
  rw [this]; rfl

open Classical in
theorem callsA_eq (E : CollEnv) (head v : Nat)
    (h : ∀ f ∈ E.pred v, ¬ E.anc head (E.flhp f (some head)) →
      f ≠ v ∧ ¬ E.isBack f v ∧ E.flhp f (some head) ≠ head) :
    callsA E head v =
      ((E.pred v).filter (fun f => decide (¬ E.anc head (E.flhp f (some head))))).map (fun f => (v, f)) := by
  unfold callsA
  refine fm_filter_map v (E.pred v) _ _ _ (fun f hf => ?_)
  by_cases a : E.anc head (E.flhp f (some head))
  · right
    refine ⟨by simp [a], fun p hp => ?_⟩
    simp only [if_neg (show ¬ ((some head : Option Nat) = none) by simp)] at hp
    split at hp
    · cases hp
    · split at hp
      · simp only [Option.some.injEq] at hp
        subst hp
        simp [a]
      · cases hp
  · left
    obtain ⟨n1, n2, n3⟩ := h f hf a
    refine ⟨by simp [a], (E.flhp f (some head), (f, v)), ?_, by simp [a], rfl⟩
    simp only [if_neg (show ¬ ((some head : Option Nat) = none) by simp)]
    rw [if_neg (fun hh => hh.elim n1 n2), if_pos (by simpa using n3)]

end

end LNF.Irreducible
