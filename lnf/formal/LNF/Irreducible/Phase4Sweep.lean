module

import LNF.Irreducible.PartialClimb
public import LNF.Irreducible.Phase3Program

public section

/-! The Phase-4 stale-pointer normalization sweep (`irred:inline:phase4_program`).

A vertex `v` is *stale* when it lies in the sweep scope `S`, is not in `loopBody`, and its header
entry is a corrected stage.  The sweep rewrites a stale vertex's entry to the first non-corrected
element of its committed chain (`normLand`, the inner `while o ∈ corrected` loop) and touches nothing
else.  `sweepRun` is the sequential program (a left-to-right pass that mutates the map as it goes);
`phase4Pt` is its pointwise specification.  The two agree because the inner loop reads only the
entries of corrected stages, and a corrected stage is never stale. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal

open Classical in
/-- The swept value of vertex `v`. -/
@[expose] noncomputable def phase4Pt (S : Nat → Prop) (M : Nat → Option Nat) (corr body : Nat → Bool) (F : Nat)
    (v : Nat) : Option Nat :=
  match M v with
  | none => none
  | some c => if S v ∧ body v = false ∧ corr c = true then normLand M corr F (some c) else some c

open Classical in
/-- One visit of the sweep: guard, climb, write. -/
@[expose] noncomputable def sweepStep (S : Nat → Prop) (corr body : Nat → Bool) (F : Nat)
    (M : Nat → Option Nat) (v : Nat) : Nat → Option Nat :=
  match M v with
  | none => M
  | some c =>
    if S v ∧ body v = false ∧ corr c = true then
      fun u => if u = v then normLand M corr F (some c) else M u
    else M

/-- The sequential sweep over a list of vertices. -/
@[expose] noncomputable def sweepRun (S : Nat → Prop) (corr body : Nat → Bool) (F : Nat) :
    (Nat → Option Nat) → List Nat → (Nat → Option Nat)
  | M, [] => M
  | M, v :: l => sweepRun S corr body F (sweepStep S corr body F M v) l

theorem normLand_congr {M M' : Nat → Option Nat} (corr : Nat → Bool)
    (h : ∀ a, corr a = true → M a = M' a) :
    ∀ k o, normLand M corr k o = normLand M' corr k o := by
  intro k
  induction k with
  | zero => intro o; rfl
  | succ k ih =>
    intro o
    cases o with
    | none => rfl
    | some a =>
      by_cases c : corr a = true
      · simp only [normLand, c, ite_true]; rw [h a c]; exact ih _
      · simp [normLand, c]

section
variable {S : Nat → Prop} {corr body : Nat → Bool} {F : Nat} {M : Nat → Option Nat}

/-- No corrected stage is stale. -/
@[expose] def NoCorrStale (S : Nat → Prop) (M : Nat → Option Nat) (corr body : Nat → Bool) : Prop :=
  ∀ a, corr a = true → ¬ (S a ∧ body a = false ∧ ∃ c, M a = some c ∧ corr c = true)

/-- The normalization climb ends at a non-corrected stage (fuel adequacy). -/
@[expose] def FuelOk (M : Nat → Option Nat) (corr : Nat → Bool) (F : Nat) (R : Nat → Prop) : Prop :=
  ∀ a o, R a → normLand M corr F (some a) = some o → corr o = false

/-- Every corrected entry of `M` lies in the fuel-adequate set `R`. -/
@[expose] def EntriesIn (M : Nat → Option Nat) (corr : Nat → Bool) (R : Nat → Prop) : Prop :=
  ∀ v c, M v = some c → corr c = true → R c

theorem sweepStep_corr (hcs : NoCorrStale S M corr body) (v : Nat) (a : Nat) (ca : corr a = true) :
    sweepStep S corr body F M v a = M a := by
  unfold sweepStep
  cases hv : M v with
  | none => rfl
  | some c =>
    by_cases g : S v ∧ body v = false ∧ corr c = true
    · simp only [g, and_self, ite_true]
      have : a ≠ v := fun e => by
        subst e; exact hcs a ca ⟨g.1, g.2.1, c, hv, g.2.2⟩
      simp [this]
    · simp [g]

theorem sweepStep_at (M : Nat → Option Nat) (v u : Nat) :
    sweepStep S corr body F M v u = if u = v then phase4Pt S M corr body F v else M u := by
  classical
  unfold sweepStep phase4Pt
  cases hv : M v with
  | none =>
    by_cases uv : u = v
    · subst uv; simp [hv]
    · simp [uv]
  | some c =>
    by_cases g : S v ∧ body v = false ∧ corr c = true
    · simp only [g, and_self, ite_true]
    · by_cases uv : u = v
      · subst uv; simp [g, hv]
      · simp [g, uv]

theorem sweepRun_eq {R : Nat → Prop} :
    ∀ (l : List Nat) (M : Nat → Option Nat), FuelOk M corr F R → EntriesIn M corr R →
      NoCorrStale S M corr body →
      ∀ u, sweepRun S corr body F M l u =
        if u ∈ l then phase4Pt S M corr body F u else M u := by
  classical
  intro l
  induction l with
  | nil => intro M _ _ _ u; simp [sweepRun]
  | cons v l ih =>
    intro M hf hR hcs u
    simp only [sweepRun]
    have cong : ∀ a, corr a = true → M a = sweepStep S corr body F M v a :=
      fun a ca => (sweepStep_corr hcs v a ca).symm
    have nl : ∀ k o, normLand M corr k o = normLand (sweepStep S corr body F M v) corr k o :=
      normLand_congr corr cong
    have hf' : FuelOk (sweepStep S corr body F M v) corr F R :=
      fun a o ra e => hf a o ra (by rw [nl]; exact e)
    have hR' : EntriesIn (sweepStep S corr body F M v) corr R := by
      intro w c e cc
      have mw := sweepStep_at (S := S) (corr := corr) (body := body) (F := F) M v w
      rw [mw] at e
      by_cases wv : w = v
      · subst wv
        simp only [if_true] at e
        unfold phase4Pt at e
        cases hv : M w with
        | none => rw [hv] at e; cases e
        | some c0 =>
          rw [hv] at e
          by_cases g : S w ∧ body w = false ∧ corr c0 = true
          · simp only [g, and_self, ite_true] at e
            exact absurd cc (by rw [hf c0 c (hR w c0 hv g.2.2) e]; simp)
          · simp only [g, ite_false, Option.some.injEq] at e
            subst e; exact hR w _ hv cc
      · simp only [wv, if_false] at e
        exact hR w c e cc
    have hcs' : NoCorrStale S (sweepStep S corr body F M v) corr body := by
      intro a ca ⟨sa, ba, c, hc, cc⟩
      rw [← cong a ca] at hc
      exact hcs a ca ⟨sa, ba, c, hc, cc⟩
    rw [ih _ hf' hR' hcs' u]
    have pt : ∀ w, w ≠ v →
        phase4Pt S (sweepStep S corr body F M v) corr body F w = phase4Pt S M corr body F w := by
      intro w wv
      have mw := sweepStep_at (S := S) (corr := corr) (body := body) (F := F) M v w
      simp only [wv, if_false] at mw
      unfold phase4Pt
      rw [mw]
      cases M w with
      | none => rfl
      | some c => simp only [nl]
    have ptv : phase4Pt S (sweepStep S corr body F M v) corr body F v =
        phase4Pt S M corr body F v := by
      have mv := sweepStep_at (S := S) (corr := corr) (body := body) (F := F) M v v
      simp only [if_true] at mv
      unfold phase4Pt at mv ⊢
      rw [mv]
      cases hv : M v with
      | none => simp [hv]
      | some c =>
        by_cases g : S v ∧ body v = false ∧ corr c = true
        · simp only [hv, g, and_self, ite_true]
          cases hl : normLand M corr F (some c) with
          | none => rfl
          | some o => simp [hf c o (hR v c hv g.2.2) hl]
        · simp [hv, g]
    by_cases ul : u ∈ l
    · have : u ∈ v :: l := List.mem_cons_of_mem _ ul
      simp only [ul, this, if_true]
      by_cases uv : u = v
      · rw [uv]; exact ptv
      · exact pt u uv
    · by_cases uv : u = v
      · have : u ∈ v :: l := by rw [uv]; exact List.mem_cons_self ..
        simp only [ul, this, if_true, if_false]
        have mv := sweepStep_at (S := S) (corr := corr) (body := body) (F := F) M v u
        rw [uv] at mv ⊢
        simpa using mv
      · have : u ∉ v :: l := by
          intro m; rcases List.mem_cons.mp m with e | e
          · exact uv e
          · exact ul e
        simp only [ul, this, if_false]
        have mv := sweepStep_at (S := S) (corr := corr) (body := body) (F := F) M v u
        simpa [uv] using mv

end

/-- Fuel adequacy: entries ascend strictly in preorder, so the normalization climb from a vertex
whose preorder number is below the fuel stops at a non-corrected stage (or runs off the chain). -/
theorem normLand_corr_false (M : Nat → Option Nat) (corr : Nat → Bool) (pre : Nat → Nat)
    (hpre : ∀ u p, M u = some p → pre p < pre u) :
    ∀ k a o, pre a < k → normLand M corr k (some a) = some o → corr o = false := by
  intro k
  induction k with
  | zero => intro a o lt; exact absurd lt (Nat.not_lt_zero _)
  | succ k ih =>
    intro a o lt e
    by_cases c : corr a = true
    · simp only [normLand, c, ite_true] at e
      cases hM : M a with
      | none => rw [hM] at e; cases k <;> simp [normLand] at e
      | some b =>
        rw [hM] at e
        exact ih b o (by have := hpre a b hM; omega) e
    · simp only [normLand, c] at e
      simp only [Bool.not_eq_true] at c
      simp at e
      subst e; exact c

theorem fuelOk_of_pre (M : Nat → Option Nat) (corr : Nat → Bool) (F : Nat) (pre : Nat → Nat)
    (hpre : ∀ u p, M u = some p → pre p < pre u) :
    FuelOk M corr F (fun a => pre a < F) :=
  fun a o ra e => normLand_corr_false M corr pre hpre F a o ra e

end LNF.Irreducible
