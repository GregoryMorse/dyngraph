module

import LNF.Irreducible.PreRank
import LNF.Irreducible.FindLoopHead
public import LNF.Irreducible.LevelClosure

public section

/-! The normalized partial `findLoopHeadPartial` (Algorithm `alg:flh`, `irred:inline:partial_climb_program`).

`flhP` transcribes the algorithm with the explicit fuel of the outer climb and of the
normalization climb.  A *dangling* vertex is one whose header is a corrected stage while it is not
itself in `loopBody`.  The normalized climb is the plain climb `flh` over the *effective map*
`Mstar` that replaces a dangling pointer by its normalization landing point `o` when `o` lies
strictly inside `T(h)` and by `NONE` (a bare representative) otherwise. -/

set_option autoImplicit false

namespace LNF.Irreducible

/-- The normalization climb: the first non-corrected element of the chain from `o`. -/
@[expose] def normLand (M : Nat → Option Nat) (corr : Nat → Bool) : Nat → Option Nat → Option Nat
  | 0, o => o
  | _ + 1, none => none
  | k + 1, some a => if corr a = true then normLand M corr k (M a) else some a

/-- The partial climb with its dangling-vertex break clause. -/
@[expose] def flhP (anc : Nat → Nat → Bool) (M : Nat → Option Nat) (corr body : Nat → Bool) (h F : Nat) :
    Nat → Nat → Nat
  | 0, x => x
  | n + 1, x =>
    match M x with
    | none => x
    | some p =>
      if anc p h = true then x
      else if corr p = true ∧ body x = false then
        match normLand M corr F (some p) with
        | some o => if o ≠ h ∧ anc h o = true then flhP anc M corr body h F n o else x
        | none => x
      else flhP anc M corr body h F n p

/-- The effective map seen by the normalized climb. -/
def Mstar (anc : Nat → Nat → Bool) (M : Nat → Option Nat) (corr body : Nat → Bool) (h F : Nat)
    (x : Nat) : Option Nat :=
  match M x with
  | none => none
  | some p =>
    if anc p h = true then some p
    else if corr p = true ∧ body x = false then
      match normLand M corr F (some p) with
      | some o => if o ≠ h ∧ anc h o = true then some o else none
      | none => none
    else some p

theorem normLand_mem (M : Nat → Option Nat) (corr : Nat → Bool) (Vs : Nat → Prop)
    (hMV : ∀ u q, M u = some q → Vs q) :
    ∀ k a o, Vs a → normLand M corr k (some a) = some o → Vs o := by
  intro k
  induction k with
  | zero => intro a o va e; simp only [normLand, Option.some.injEq] at e; subst e; exact va
  | succ k ih =>
    intro a o va e
    by_cases c : corr a = true
    · simp only [normLand, c, ite_true] at e
      cases hM : M a with
      | none =>
        rw [hM] at e
        cases k <;> simp [normLand] at e
      | some b =>
        rw [hM] at e
        exact ih b o (hMV a b hM) e
    · simp [normLand, c] at e; subst e; exact va

theorem flhP_eq (anc : Nat → Nat → Bool) (Vs : Nat → Prop)
    (hs : ∀ a b, Vs a → Vs b → anc a b = true → anc b a = true → a = b)
    (M : Nat → Option Nat) (hMV : ∀ u q, M u = some q → Vs q) (corr body : Nat → Bool)
    (h F : Nat) (hh : Vs h) :
    ∀ n x, flhP anc M corr body h F n x = flh anc (Mstar anc M corr body h F) h n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    cases hM : M x with
    | none => simp [flhP, flh, Mstar, hM]
    | some p =>
      by_cases a : anc p h = true
      · simp [flhP, flh, Mstar, hM, a]
      · by_cases d : corr p = true ∧ body x = false
        · cases hl : normLand M corr F (some p) with
          | none => simp [flhP, flh, Mstar, hM, a, d, hl]
          | some o =>
            by_cases c : o ≠ h ∧ anc h o = true
            · have nao : ¬ anc o h = true := fun ao =>
                c.1 (hs o h (normLand_mem M corr Vs hMV F p o (hMV x p hM) hl) hh ao c.2)
              simp [flhP, flh, Mstar, hM, a, d, hl, c, nao, ih]
            · simp [flhP, flh, Mstar, hM, a, d, hl, c]
        · simp [flhP, flh, Mstar, hM, a, d, ih]

theorem normLand_anc {G : Flow} {M : Nat → Option Nat} (corr : Nat → Bool)
    (hC : ∀ u p, M u = some p → G.anc p u = true) :
    ∀ k a o, normLand M corr k (some a) = some o → G.anc o a = true := by
  intro k
  induction k with
  | zero => intro a o e; simp only [normLand, Option.some.injEq] at e; subst e; exact anc_refl G _
  | succ k ih =>
    intro a o e
    by_cases c : corr a = true
    · simp only [normLand, c, ite_true] at e
      cases hM : M a with
      | none =>
        rw [hM] at e
        cases k <;> simp [normLand] at e
      | some b =>
        rw [hM] at e
        exact anc_trans (ih b o e) (hC a b hM)
    · simp [normLand, c] at e
      subst e; exact anc_refl G _

/-- **Normalized partial climb (conditional on the mixed-state invariant).**  Suppose that at the
start of stage `h` the construction state `st` after `done` and the maintained map `M` (with the
sets `corrected` and `loopBody`) satisfy: (A) every stage-`done` header is in the map, and a
header that is a corrected stage is claimed (in `loopBody`); (B1) a dangling vertex of `T(h)` not
yet claimed by any finished stage has its normalization landing point outside `T(h)` or at `h`
(bare representative); (B2) any other unclaimed vertex of `T(h)` points outside the level; (C)
entries ascend.  Then `findLoopHeadPartial` agrees with the construction's representative. -/
theorem liftAgrees_partial {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') (M : Nat → Option Nat) (corr body : Nat → Bool) (F n : Nat)
    (hn : ∀ w ∈ G.verts, G.rk w < n)
    (hv : ∀ u p, M u = some p → p ∈ G.verts)
    (hA : ∀ u p, G.anc h u = true → (done.foldl (step G) CState.init).hdr u = some p →
      (M u = some p ∧ (corr p = true → body u = true)) ∨
      (∃ p0, M u = some p0 ∧ G.anc p0 h = false ∧ corr p0 = true ∧ body u = false ∧
        normLand M corr F (some p0) = some p ∧ p ≠ h ∧ G.anc h p = true))
    (hB1 : ∀ u, u ∈ G.verts → G.anc h u = true →
      (done.foldl (step G) CState.init).hdr u = none → ∀ p0, M u = some p0 →
      G.anc p0 h = false → corr p0 = true → body u = false →
      ∀ o, normLand M corr F (some p0) = some o → o ≠ h → G.anc h o = true → False)
    (hB2 : ∀ u, u ∈ G.verts → G.anc h u = true →
      (done.foldl (step G) CState.init).hdr u = none → ∀ p0, M u = some p0 →
      ¬ (corr p0 = true ∧ body u = false) → G.anc p0 h = true)
    (hC : ∀ u p, M u = some p → G.anc p u = true) :
    LiftAgrees G (done.foldl (step G) CState.init) h (flhP G.anc M corr body h F n) := by
  have hs : ∀ a b, a ∈ G.verts → b ∈ G.verts → G.anc a b = true → G.anc b a = true → a = b := by
    intro a b va vb ab ba
    simp only [Flow.anc, decide_eq_true_eq] at ab ba
    exact c.good.preInj a va b vb (Nat.le_antisymm ab.1 ba.1)
  have hhv : h ∈ G.verts := (c.memO h).mp (by rw [c.eq]; simp)
  have eq : flhP G.anc M corr body h F n = flh G.anc (Mstar G.anc M corr body h F) h n :=
    funext fun x => flhP_eq G.anc (fun v => v ∈ G.verts) hs M hv corr body h F hhv n x
  rw [eq]
  refine liftAgrees_of_mixed c (Mstar G.anc M corr body h F) n hn ?_ ?_ ?_
  · intro u p au e
    rcases hA u p au e with ⟨m, cb⟩ | ⟨p0, m0, a0, c0, b0, l0, ne0, anc0⟩
    · by_cases a : G.anc p h = true
      · simp [Mstar, m, a]
      · have nd : ¬ (corr p = true ∧ body u = false) := fun d => by
          rw [cb d.1] at d; exact absurd d.2 (by simp)
        simp [Mstar, m, a, nd]
    · simp [Mstar, m0, a0, c0, b0, l0, ne0, anc0]
  · intro u uv au hu p e
    unfold Mstar at e
    cases hM : M u with
    | none => rw [hM] at e; cases e
    | some p0 =>
      rw [hM] at e
      by_cases a : G.anc p0 h = true
      · simp only [a, ite_true, Option.some.injEq] at e; subst e; exact a
      · by_cases d : corr p0 = true ∧ body u = false
        · simp only [a, d, and_self, ite_true, ite_false] at e
          cases hl : normLand M corr F (some p0) with
          | none => rw [hl] at e; cases e
          | some o =>
            rw [hl] at e
            by_cases cd : o ≠ h ∧ G.anc h o = true
            · exact (hB1 u uv au hu p0 hM (by simpa using a) d.1 d.2 o hl cd.1 cd.2).elim
            · simp only [cd, ite_false] at e; cases e
        · simp only [a, d, ite_false] at e
          cases e
          exact hB2 u uv au hu _ hM d
  · intro u p e
    unfold Mstar at e
    cases hM : M u with
    | none => rw [hM] at e; cases e
    | some p0 =>
      rw [hM] at e
      by_cases a : G.anc p0 h = true
      · simp only [a, ite_true, Option.some.injEq] at e; subst e; exact hC u _ hM
      · by_cases d : corr p0 = true ∧ body u = false
        · cases hl : normLand M corr F (some p0) with
          | none => simp [a, d, hl] at e
          | some o =>
            by_cases cd : o ≠ h ∧ G.anc h o = true
            · simp [a, d, hl, cd] at e
              subst e
              exact anc_trans (normLand_anc corr hC F p0 _ hl) (hC u p0 hM)
            · simp [a, d, hl, cd] at e
        · simp only [a, d, ite_false] at e
          cases e; exact hC u _ hM

/-- The hypotheses of `liftAgrees_partial` other than the context and fuel: the mixed-state
invariant of a maintained map `M` (with `corrected` and `loopBody`) at the start of stage `h`. -/
structure PartialHyps (G : Flow) (done : List Nat) (h : Nat) (M : Nat → Option Nat)
    (corr body : Nat → Bool) (F : Nat) : Prop where
  hv : ∀ u p, M u = some p → p ∈ G.verts
  hA : ∀ u p, G.anc h u = true → (done.foldl (step G) CState.init).hdr u = some p →
      (M u = some p ∧ (corr p = true → body u = true)) ∨
      (∃ p0, M u = some p0 ∧ G.anc p0 h = false ∧ corr p0 = true ∧ body u = false ∧
        normLand M corr F (some p0) = some p ∧ p ≠ h ∧ G.anc h p = true)
  hB1 : ∀ u, u ∈ G.verts → G.anc h u = true →
      (done.foldl (step G) CState.init).hdr u = none → ∀ p0, M u = some p0 →
      G.anc p0 h = false → corr p0 = true → body u = false →
      ∀ o, normLand M corr F (some p0) = some o → o ≠ h → G.anc h o = true → False
  hB2 : ∀ u, u ∈ G.verts → G.anc h u = true →
      (done.foldl (step G) CState.init).hdr u = none → ∀ p0, M u = some p0 →
      ¬ (corr p0 = true ∧ body u = false) → G.anc p0 h = true
  hC : ∀ u p, M u = some p → G.anc p u = true

theorem liftAgrees_of_hyps {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') {M : Nat → Option Nat} {corr body : Nat → Bool} {F : Nat}
    (H : PartialHyps G done h M corr body F) (n : Nat) (hn : ∀ w ∈ G.verts, G.rk w < n) :
    LiftAgrees G (done.foldl (step G) CState.init) h (flhP G.anc M corr body h F n) :=
  liftAgrees_partial c M corr body F n hn H.hv H.hA H.hB1 H.hB2 H.hC

end LNF.Irreducible
