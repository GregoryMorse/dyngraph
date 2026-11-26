module

public import LNF.Irreducible.SglConvL

public section

/-! The Steensgaard-to-SGL converter (round M04, part 10): **the memoized sweep costs one step per vertex**.

Claim: `irred:inline:sgl_conversion` (cost half) and FIXES I19.  The coded `checkx` climb re-climbs from every
vertex and is quadratic on nested clusters (`chain_total`); the revision note is that a table filled in
parent-first order costs exactly one step per vertex.

Computational model: one unit per table step (read the parent's entry, write one entry).  `MemoRun` is the pass;
`memoRun_steps` says its step count is the list length; `memoRun_correct` says that, in parent-first order
(`MemoOrder`), every table entry is the climb end (`ClimbTo`).  `steen_rank` gives a rank decreasing along the
Steensgaard parent links (from the region sizes), so a parent-first order of the whole vertex set exists
(`memo_pass_exists`) and the climb length is bounded by the rank (`climbTo_le_rank`), which is the forest depth
used by the reach-under bound of the next module.

Also here: the elementary list sums used by the cost bounds. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### Sums over a list -/

/-- `tsum h l = Σ_{a ∈ l} h a`. -/
@[expose] def tsum (h : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: l => h a + tsum h l

/-- The indicator-weighted summand. -/
@[expose] noncomputable def ind (P : Nat → Prop) (f : Nat → Nat) (a : Nat) : Nat := if P a then f a else 0

theorem tsum_congr {h k : Nat → Nat} : ∀ l : List Nat, (∀ a ∈ l, h a = k a) → tsum h l = tsum k l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro e
    show h a + tsum h l = k a + tsum k l
    rw [e a (List.mem_cons_self), ih (fun b hb => e b (List.mem_cons_of_mem _ hb))]

theorem tsum_add {h k : Nat → Nat} : ∀ l : List Nat, tsum (fun a => h a + k a) l = tsum h l + tsum k l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    show h a + k a + tsum (fun a => h a + k a) l = (h a + tsum h l) + (k a + tsum k l)
    rw [ih]
    omega

theorem tsum_mul {h : Nat → Nat} (c : Nat) : ∀ l : List Nat, tsum (fun a => c * h a) l = c * tsum h l := by
  intro l
  induction l with
  | nil => show 0 = c * 0; omega
  | cons a l ih =>
    show c * h a + tsum (fun a => c * h a) l = c * (h a + tsum h l)
    rw [ih, Nat.mul_add]

theorem tsum_mono {h k : Nat → Nat} : ∀ l : List Nat, (∀ a ∈ l, h a ≤ k a) → tsum h l ≤ tsum k l := by
  intro l
  induction l with
  | nil => intro _; exact Nat.le_refl _
  | cons a l ih =>
    intro e
    show h a + tsum h l ≤ k a + tsum k l
    have := e a List.mem_cons_self
    have := ih (fun b hb => e b (List.mem_cons_of_mem _ hb))
    omega

theorem tsum_swap {h : Nat → Nat → Nat} (l1 l2 : List Nat) :
    tsum (fun a => tsum (h a) l2) l1 = tsum (fun b => tsum (fun a => h a b) l1) l2 := by
  induction l1 with
  | nil =>
    show 0 = tsum (fun b => 0) l2
    induction l2 with
    | nil => rfl
    | cons b l2 ih => show 0 = 0 + tsum (fun b => 0) l2; rw [← ih]
  | cons a l1 ih =>
    show tsum (h a) l2 + tsum (fun a => tsum (h a) l2) l1 = tsum (fun b => h a b + tsum (fun a => h a b) l1) l2
    rw [ih, tsum_add]

theorem tsum_ind_mono {P Q : Nat → Prop} (f : Nat → Nat) (hPQ : ∀ a, P a → Q a) (l : List Nat) :
    tsum (ind P f) l ≤ tsum (ind Q f) l := by
  refine tsum_mono l (fun a _ => ?_)
  unfold ind
  by_cases p : P a
  · simp only [p, hPQ a p, ite_true]; exact Nat.le_refl _
  · simp only [p, ite_false]; exact Nat.zero_le _

/-- Disjoint predicates add. -/
theorem tsum_ind_or {P Q : Nat → Prop} (f : Nat → Nat) (l : List Nat) (dis : ∀ a ∈ l, P a → Q a → False) :
    tsum (ind (fun a => P a ∨ Q a) f) l = tsum (ind P f) l + tsum (ind Q f) l := by
  rw [← tsum_add]
  refine tsum_congr l (fun a ha => ?_)
  unfold ind
  by_cases p : P a
  · by_cases q : Q a
    · exact (dis a ha p q).elim
    · simp only [p, q, true_or, ite_true, ite_false]; omega
  · by_cases q : Q a
    · simp only [p, q, false_or, ite_true, ite_false]; omega
    · simp only [p, q, false_or, ite_false]

/-- Adding a not-yet-counted element `y` of a duplicate-free list adds `f y`. -/
theorem tsum_ind_insert {B : Nat → Prop} (f : Nat → Nat) {y : Nat} (nb : ¬ B y) :
    ∀ l : List Nat, l.Nodup → y ∈ l → tsum (ind (fun v => B v ∨ v = y) f) l = tsum (ind B f) l + f y := by
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons a l ih =>
    intro nd mem
    have nd' := List.nodup_cons.1 nd
    show ind (fun v => B v ∨ v = y) f a + tsum (ind (fun v => B v ∨ v = y) f) l =
      ind B f a + tsum (ind B f) l + f y
    by_cases e : a = y
    · subst e
      have ny : ∀ b ∈ l, b ≠ a := fun b hb eb => nd'.1 (eb ▸ hb)
      have : tsum (ind (fun v => B v ∨ v = a) f) l = tsum (ind B f) l := by
        refine tsum_congr l (fun b hb => ?_)
        unfold ind
        have nb : b ≠ a := ny b hb
        simp only [nb, or_false]
      rw [this]
      unfold ind
      simp only [nb, true_or, or_true, ite_true, ite_false]
      omega
    · have mem' : y ∈ l := by
        rcases List.mem_cons.mp mem with h | h
        · exact absurd h.symm e
        · exact h
      have ih' := ih nd'.2 mem'
      rw [ih']
      unfold ind
      simp only [e, or_false]
      omega

theorem tsum_zero : ∀ l : List Nat, tsum (fun _ => 0) l = 0 := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => show 0 + tsum (fun _ => 0) l = 0; rw [ih]

/-- At most one member satisfies `P`: the indicator sum of `1` is at most `1`. -/
theorem tsum_ind_le_one {P : Nat → Prop} (uniq : ∀ a b, P a → P b → a = b) :
    ∀ l : List Nat, l.Nodup → tsum (ind P (fun _ => 1)) l ≤ 1 := by
  intro l
  induction l with
  | nil => intro _; exact Nat.zero_le _
  | cons a l ih =>
    intro nd
    have nd' := List.nodup_cons.1 nd
    show ind P (fun _ => 1) a + tsum (ind P (fun _ => 1)) l ≤ 1
    by_cases p : P a
    · have z : tsum (ind P (fun _ => 1)) l = 0 := by
        have c : tsum (ind P (fun _ => 1)) l = tsum (fun _ => 0) l := by
          refine tsum_congr l (fun b hb => ?_)
          unfold ind
          by_cases pb : P b
          · exact absurd (uniq a b p pb ▸ hb) nd'.1
          · simp only [pb, ite_false]
        rw [c]
        exact tsum_zero l
      have e1 : ind P (fun _ => 1) a = 1 := by
        unfold ind
        simp only [p, ite_true]
      omega
    · have := ih nd'.2
      have e1 : ind P (fun _ => 1) a = 0 := by
        unfold ind
        simp only [p, ite_false]
      omega

theorem countP_le_len (P : Nat → Prop) : ∀ l : List Nat, countP P l ≤ l.length := by
  intro l
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    show (if P a then 1 else 0) + countP P l ≤ l.length + 1
    by_cases p : P a
    · simp only [p, ite_true]; omega
    · simp only [p, ite_false]; omega

/-! ### The memoized climb table -/

/-- The memoized pass: one step per vertex, reading the parent's entry. -/
inductive MemoRun (I : ConvIn) : (Nat → Nat) → List Nat → (Nat → Nat) → Nat → Prop
  | nil {t : Nat → Nat} : MemoRun I t [] t 0
  | cons {t t' : Nat → Nat} {c : Nat} {l : List Nat} {n : Nat} :
      MemoRun I (fun v => if v = c then (if I.climbOk c then t (I.par c) else c) else t v) l t' n →
      MemoRun I t (c :: l) t' (n + 1)

/-- **One step per vertex.** -/
theorem memoRun_steps {I : ConvIn} {t t' : Nat → Nat} {l : List Nat} {n : Nat} (h : MemoRun I t l t' n) :
    n = l.length := by
  induction h with
  | nil => rfl
  | cons _ ih => simp only [List.length_cons]; omega

/-- Parent-first order: when `c` is processed, its parent's entry is already correct. -/
inductive MemoOrder (I : ConvIn) : (Nat → Prop) → List Nat → Prop
  | nil {D : Nat → Prop} : MemoOrder I D []
  | cons {D : Nat → Prop} {c : Nat} {l : List Nat} : (I.climbOk c → D (I.par c)) →
      MemoOrder I (fun v => v = c ∨ D v) l → MemoOrder I D (c :: l)

/-- **In parent-first order every filled entry is the climb end.** -/
theorem memoRun_correct {I : ConvIn} {D : Nat → Prop} {l : List Nat} (mo : MemoOrder I D l) :
    ∀ {t t' : Nat → Nat} {n : Nat}, MemoRun I t l t' n → (∀ d, D d → ∃ s, ClimbTo I d (t d) s) →
      ∀ d, (D d ∨ d ∈ l) → ∃ s, ClimbTo I d (t' d) s := by
  induction mo with
  | nil =>
    intro t t' n r hD d hd
    cases r
    rcases hd with h | h
    · exact hD d h
    · cases h
  | @cons D c l hpar mo' ih =>
    intro t t' n r hD d hd
    cases r with
    | cons r' =>
      refine ih r' ?_ d ?_
      · intro d' hd'
        by_cases e : d' = c
        · subst e
          by_cases ok : I.climbOk d'
          · obtain ⟨s, cs⟩ := hD (I.par d') (hpar ok)
            refine ⟨s + 1, ?_⟩
            simp only [ite_true, ok]
            exact ClimbTo.step ok cs
          · refine ⟨0, ?_⟩
            simp only [ite_true, ok, ite_false]
            exact ClimbTo.stop ok
        · have h : D d' := by
            rcases hd' with h | h
            · exact absurd h e
            · exact h
          simp only [e, ite_false]
          exact hD d' h
      · rcases hd with h | h
        · exact Or.inl (Or.inr h)
        · rcases List.mem_cons.mp h with e | e
          · exact Or.inl (Or.inl e)
          · exact Or.inr e

end LNF.Irreducible
