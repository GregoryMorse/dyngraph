module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase3A

public section

/-! The superseded break clause (`irred:inline:repair_tail_preconditions`).  Earlier revisions'
partial climb popped every dangling vertex whose entry is a corrected stage.  The normalized climb
`flhP` differs from it exactly at a read-through, and on the deletion side a read-through happens
exactly at a vertex whose finished-stage header lies strictly inside the rebuild, which is where the
construction reads the vertex through that stage (`clause_A_del`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The superseded partial climb: its break clause pops a dangling vertex unconditionally. -/
def flhU (anc : Nat → Nat → Bool) (M : Nat → Option Nat) (corr body : Nat → Bool) (h : Nat) :
    Nat → Nat → Nat
  | 0, x => x
  | n + 1, x =>
    match M x with
    | none => x
    | some p =>
      if anc p h = true then x
      else if corr p = true ∧ body x = false then x
      else flhU anc M corr body h n p

/-- The read-through configuration at `x`: a dangling vertex whose entry is a corrected stage,
with the normalization climb landing strictly inside `T(h)`. -/
def ReadThrough (anc : Nat → Nat → Bool) (M : Nat → Option Nat) (corr body : Nat → Bool)
    (h F x : Nat) : Prop :=
  ∃ p o, M x = some p ∧ anc p h = false ∧ corr p = true ∧ body x = false ∧
    normLand M corr F (some p) = some o ∧ o ≠ h ∧ anc h o = true

section
variable (anc : Nat → Nat → Bool) (M : Nat → Option Nat) (corr body : Nat → Bool) (h F : Nat)

/-- **The two climbs agree wherever no read-through fires.** -/
theorem flhU_eq_flhP (no : ∀ x, ¬ ReadThrough anc M corr body h F x) :
    ∀ n x, flhU anc M corr body h n x = flhP anc M corr body h F n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    cases hM : M x with
    | none => simp [flhU, flhP, hM]
    | some p =>
      by_cases ha : anc p h = true
      · simp [flhU, flhP, hM, ha]
      · by_cases hd : corr p = true ∧ body x = false
        · cases hl : normLand M corr F (some p) with
          | none => simp [flhU, flhP, hM, ha, hd, hl]
          | some o =>
            by_cases ho : o ≠ h ∧ anc h o = true
            · exact absurd ⟨p, o, hM, by simpa using ha, hd.1, hd.2, hl, ho.1, ho.2⟩ (no x)
            · simp only [flhU, flhP, hM, if_neg ha, if_pos hd, hl, if_neg ho]
        · simp only [flhU, flhP, hM, if_neg ha, if_neg hd, ih]

/-- **At a read-through the superseded climb pops the vertex**, while the normalized climb
continues from the landing stage strictly inside `T(h)`. -/
theorem flhU_readThrough {x p o : Nat} (n : Nat) (hM : M x = some p) (ha : anc p h = false)
    (hc : corr p = true) (hb : body x = false) (hl : normLand M corr F (some p) = some o)
    (ho : o ≠ h) (hho : anc h o = true) :
    flhU anc M corr body h (n + 1) x = x ∧
      flhP anc M corr body h F (n + 1) x = flhP anc M corr body h F n o := by
  have na : ¬ anc p h = true := by simp [ha]
  have hd : corr p = true ∧ body x = false := ⟨hc, hb⟩
  constructor
  · simp only [flhU, hM, if_neg na, if_pos hd]
  · simp only [flhP, hM, if_neg na, if_pos hd, hl, if_pos (And.intro ho hho)]

end

section
variable {C C' : NConf Nat} {verts O Oc done R' : List Nat} {h : Nat}
variable (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
  (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
    SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
  (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)

include D hsig hsig0 in
/-- **The superseded break clause errs exactly in the read-through configuration** (deletion
side).  For a vertex `u` of `T(h)` with a finished-stage header `p`, either the maintained map
shows `p` directly -- a step both climbs take alike -- or `u` is a read-through landing on `p`
strictly inside `T(h)`: the superseded climb pops `u` there, the normalized climb continues from
`p`, the stage through which the construction reads `u`. -/
theorem superseded_break_clause_del
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    (u p : Nat) (au : (Flow.ofConfiguration C' verts).anc h u = true)
    (hd : (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u = some p) :
    (mixMap C C' verts Oc done All sig u = some p ∧
        (corrOf done All p = true → bodyOf' C' verts done All u = true)) ∨
      (ReadThrough (Flow.ofConfiguration C' verts).anc (mixMap C C' verts Oc done All sig)
          (corrOf done All) (bodyOf' C' verts done All) h F u ∧
        ∀ k, flhU (Flow.ofConfiguration C' verts).anc (mixMap C C' verts Oc done All sig)
            (corrOf done All) (bodyOf' C' verts done All) h (k + 1) u = u ∧
          flhP (Flow.ofConfiguration C' verts).anc (mixMap C C' verts Oc done All sig)
              (corrOf done All) (bodyOf' C' verts done All) h F (k + 1) u =
            flhP (Flow.ofConfiguration C' verts).anc (mixMap C C' verts Oc done All sig)
              (corrOf done All) (bodyOf' C' verts done All) h F k p) := by
  rcases clause_A_del D All sig hsig hsig0 c F n hn hF hcov hB u p au hd with l |
    ⟨p0, hM, ha, hc, hb, hl, hne, hho⟩
  · exact Or.inl l
  · exact Or.inr ⟨⟨p0, p, hM, ha, hc, hb, hl, hne, hho⟩,
      fun k => flhU_readThrough _ _ _ _ _ _ k hM ha hc hb hl hne hho⟩

end

end LNF.Irreducible
