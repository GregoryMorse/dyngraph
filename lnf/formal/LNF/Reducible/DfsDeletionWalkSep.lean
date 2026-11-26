module

public import LNF.Reducible.DfsDeletionWalkCover

public section

/-! The oracle walk replays the old tour up to `c0` (`DFS_DELETION_PROOF.md` W1): its event list splits
    into the early events (non-`C` events with old time `< a y`) followed by events none of which is
    early.  So every early event precedes every `C`-event and every late event.  Proof by induction over
    the walk: a vertex that ends before `a y` emits only early events (its groups are empty: no forward-
    cross edge into `C`), a vertex that starts after `b y` emits none, and an ancestor of `y` emits early
    events up to its path kid and none after it. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- early event: outside `C`, old time before `a y` -/
@[expose] def earlyEv (c : Cfg W) (I : WIn W) (e : W × Bool) : Bool :=
  !(inCW I e.1) && decide (timeOf I.a I.b e < I.a c.y)

/-- early events first, then none -/
@[expose] def SepL (c : Cfg W) (I : WIn W) (L : List (W × Bool)) : Prop :=
  ∃ A B, L = A ++ B ∧ (∀ e ∈ A, earlyEv c I e = true) ∧ (∀ e ∈ B, earlyEv c I e = false)

theorem sep_all (c : Cfg W) (I : WIn W) (L : List (W × Bool)) (h : ∀ e ∈ L, earlyEv c I e = true) :
    SepL c I L := ⟨L, [], by simp, h, fun e he => by simp at he⟩

theorem sep_none (c : Cfg W) (I : WIn W) (L : List (W × Bool)) (h : ∀ e ∈ L, earlyEv c I e = false) :
    SepL c I L := ⟨[], L, by simp, fun e he => by simp at he, h⟩

theorem sep_early_left (c : Cfg W) (I : WIn W) (L1 L2 : List (W × Bool)) (h1 : ∀ e ∈ L1, earlyEv c I e = true)
    (h2 : SepL c I L2) : SepL c I (L1 ++ L2) := by
  obtain ⟨A, B, rfl, hA, hB⟩ := h2
  refine ⟨L1 ++ A, B, by simp, fun e he => ?_, hB⟩
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact hA e h

theorem sep_none_right (c : Cfg W) (I : WIn W) (L1 L2 : List (W × Bool)) (h1 : SepL c I L1)
    (h2 : ∀ e ∈ L2, earlyEv c I e = false) : SepL c I (L1 ++ L2) := by
  obtain ⟨A, B, rfl, hA, hB⟩ := h1
  refine ⟨A, B ++ L2, by simp, hA, fun e he => ?_⟩
  rcases List.mem_append.mp he with h | h
  · exact hB e h
  · exact h2 e h

/-- in a split list, an early event precedes every non-early one -/
theorem sep_before (c : Cfg W) (I : WIn W) (L : List (W × Bool)) (h : SepL c I L) (e1 e2 : W × Bool)
    (h1 : e1 ∈ L) (he1 : earlyEv c I e1 = true) (h2 : e2 ∈ L) (he2 : earlyEv c I e2 = false) :
    Before L e1 e2 := by
  obtain ⟨A, B, rfl, hA, hB⟩ := h
  have m1 : e1 ∈ A := by
    rcases List.mem_append.mp h1 with m | m
    · exact m
    · rw [hB e1 m] at he1; exact absurd he1 (by simp)
  have m2 : e2 ∈ B := by
    rcases List.mem_append.mp h2 with m | m
    · rw [hA e2 m] at he2; exact absurd he2 (by simp)
    · exact m
  exact before_of_mem A B e1 e2 m1 m2

/-- non-`C` events of a walk call belong to descendants of the called vertex -/
theorem walkW_desc (c : Cfg W) (I : WIn W) (H : WHyp c I) (nb n : Nat) (q : W) (M : List W)
    (hq : inCW I q = false) (e : W × Bool) (he : e ∈ (walkW c I nb n q M).1) (heC : inCW I e.1 = false) :
    Desc I.a I.b q e.1 := by
  have h1 : e ∈ (walkW c I nb n q M).1.filter (notCEv I) := List.mem_filter.mpr ⟨he, by simp [notCEv, heC]⟩
  rw [walkW_proj_of c I H nb n q M hq, ← otour_filter c I H n q hq] at h1
  exact otour_desc c I.T0 I.a I.b H.old n q e (List.mem_filter.mp h1).1

theorem kid_before_mem (c : Cfg W) (I : WIn W) (q k : W) (hk : k ∈ kidsBefore c I q) :
    k ∈ kidsOf c I.T0 q ∧ k ≠ c.y ∧ I.a k < I.a c.y := by
  have h1 := List.mem_filter.mp hk
  have h2 := List.mem_filter.mp h1.1
  exact ⟨h2.1, by simpa using h2.2, by simpa using h1.2⟩

theorem kid_after_mem (c : Cfg W) (I : WIn W) (q k : W) (hk : k ∈ kidsAfter c I q) :
    k ∈ kidsOf c I.T0 q ∧ k ≠ c.y ∧ I.b c.y < I.a k := by
  have h1 := List.mem_filter.mp hk
  have h2 := List.mem_filter.mp h1.1
  exact ⟨h2.1, by simpa using h2.2, by simpa using h1.2⟩

/-- a vertex ending before `a y` has an empty group -/
theorem grpOf_early (c : Cfg W) (I : WIn W) (H : WHyp c I) (q : W) (hq : I.b q < I.a c.y) :
    grpOf c I q = [] := by
  unfold grpOf
  rw [List.filter_eq_nil_iff]
  intro z hz hgz
  have hzC := (H.cl_iff z).mp hz
  have hqr : q ≠ c.root := by
    intro e; subst e
    have := (H.old.rootAll c.y).2; have := H.old.ab c.y; omega
  simp only [decide_eq_true_eq] at hgz
  rcases hgz with h | h
  · exact hqr h
  · have := H.nofwd q z h; have := hzC.1; omega

/-- a vertex ending before `a y`: its walk emits no `C`-event -/
theorem walkW_early_noC (c : Cfg W) (I : WIn W) (H : WHyp c I) (nb : Nat) :
    ∀ (n : Nat) (q : W) (M : List W), I.b q < I.a c.y → ∀ e ∈ (walkW c I nb n q M).1, inCW I e.1 = false := by
  intro n
  induction n with
  | zero => intro q M _ e he; simp [walkW] at he
  | succ n ih =>
    intro q M hq e he
    have hseq : ∀ (l : List W), (∀ k ∈ l, I.b k < I.a c.y) → ∀ (M' : List W),
        ∀ e ∈ (seqL (walkW c I nb n) l M').1, inCW I e.1 = false := by
      intro l
      induction l with
      | nil => intro _ M' e he; simp [seqL] at he
      | cons v l ihl =>
        intro hl M' e he
        simp only [seqL] at he
        rcases List.mem_append.mp he with h | h
        · exact ih v M' (hl v List.mem_cons_self) e h
        · exact ihl (fun k hk => hl k (List.mem_cons_of_mem _ hk)) _ e h
    have hqC : inCW I q = false := by
      cases h : inCW I q with
      | false => rfl
      | true =>
        have := ((inCW_iff c I H q).mp h).2; have := H.old.ab q; have := H.old.ab c.y
        have := ((inCW_iff c I H q).mp h).1; omega
    have hkid : ∀ k ∈ kidsOf c I.T0 q, I.b k < I.a c.y := by
      intro k hk; have := H.old.kidIn q k hk; omega
    simp only [walkW, grpOf_early c I H q hq, blkL, List.append_nil] at he
    rcases List.mem_cons.mp he with h | h
    · rw [h]; exact hqC
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact hseq _ (fun k hk => hkid k (kid_before_mem c I q k hk).1) M e h
        · exact hseq _ (fun k hk => hkid k (kid_after_mem c I q k hk).1) _ e h
      · simp at h; rw [h]; exact hqC

/-- the split of the walk of a non-`C` vertex -/
theorem walkW_sep (c : Cfg W) (I : WIn W) (H : WHyp c I) (nb : Nat) :
    ∀ (n : Nat) (q : W) (M : List W), inCW I q = false → SepL c I (walkW c I nb n q M).1 := by
  intro n
  induction n with
  | zero => intro q M _; exact sep_all c I [] (fun e he => by simp at he)
  | succ n ih =>
    intro q M hq
    have hab := H.old.ab q
    have hy := H.old.ab c.y
    by_cases hearly : I.b q < I.a c.y
    · -- everything early
      apply sep_all
      intro e he
      have hC := walkW_early_noC c I H nb (n + 1) q M hearly e he
      have hd := walkW_desc c I H nb (n + 1) q M hq e he hC
      have := H.old.ab e.1
      unfold earlyEv timeOf
      simp only [hC, Bool.not_false, Bool.true_and, decide_eq_true_eq]
      cases e.2 <;> simp <;> (have := hd.1; have := hd.2; omega)
    · by_cases hlate : I.b c.y < I.a q
      · -- nothing early
        apply sep_none
        intro e he
        unfold earlyEv
        cases hC : inCW I e.1 with
        | true => simp
        | false =>
          have hd := walkW_desc c I H nb (n + 1) q M hq e he hC
          have := H.old.ab e.1
          simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
          unfold timeOf
          cases e.2 <;> simp <;> (have := hd.1; omega)
      · -- an ancestor of `y`: early up to its path kid
        have hqy : I.a q < I.a c.y := by
          rcases notC_split c I H q hq with h | h
          · exact h
          · exact absurd h hlate
        -- the before-kids: early walks, then at most one splitting walk at the end
        have hbk : ∀ (l : List W), (∀ k ∈ l, k ∈ kidsBefore c I q) →
            l.Pairwise (fun v w => I.a v < I.a w) → ∀ (M' : List W),
            SepL c I (seqL (walkW c I nb n) l M').1 := by
          intro l
          induction l with
          | nil => intro _ _ M'; exact sep_all c I [] (fun e he => by simp at he)
          | cons k l ihl =>
            intro hl hs M'
            have hk := kid_before_mem c I q k (hl k List.mem_cons_self)
            have hkC := kid_notC c I H q hq k hk.1 hk.2.1
            simp only [seqL]
            by_cases hkb : I.b k < I.a c.y
            · apply sep_early_left
              · intro e he
                have hC := walkW_early_noC c I H nb n k M' hkb e he
                have hd := walkW_desc c I H nb n k M' hkC e he hC
                have := H.old.ab e.1
                unfold earlyEv timeOf
                simp only [hC, Bool.not_false, Bool.true_and, decide_eq_true_eq]
                cases e.2 <;> simp <;> (have := hd.1; have := hd.2; omega)
              · exact ihl (fun v hv => hl v (List.mem_cons_of_mem _ hv)) (List.pairwise_cons.mp hs).2 _
            · -- `k` contains `y`: no later before-kid
              have hnil : l = [] := by
                cases l with
                | nil => rfl
                | cons k' l' =>
                  have hk' := kid_before_mem c I q k' (hl k' (List.mem_cons_of_mem _ List.mem_cons_self))
                  have hlt := (List.pairwise_cons.mp hs).1 k' List.mem_cons_self
                  have hdj := kids_disj c I.T0 I.a I.b H.old q k k' hk.1 hk'.1 hlt
                  omega
              subst hnil
              simp only [seqL, List.append_nil]
              exact ih k M' hkC
        have hsorted : (kidsBefore c I q).Pairwise (fun v w => I.a v < I.a w) :=
          List.Pairwise.filter _ (List.Pairwise.filter _ (H.old.sorted q))
        have hX1 := hbk (kidsBefore c I q) (fun k hk => hk) hsorted M
        have hnone_after : ∀ (l : List W), (∀ k ∈ l, k ∈ kidsAfter c I q) → ∀ (M' : List W),
            ∀ e ∈ (seqL (walkW c I nb n) l M').1, earlyEv c I e = false := by
          intro l
          induction l with
          | nil => intro _ M' e he; simp [seqL] at he
          | cons k l ihl =>
            intro hl M' e he
            simp only [seqL] at he
            rcases List.mem_append.mp he with h | h
            · have hk := kid_after_mem c I q k (hl k List.mem_cons_self)
              have hkC := kid_notC c I H q hq k hk.1 hk.2.1
              unfold earlyEv
              cases hC : inCW I e.1 with
              | true => simp
              | false =>
                have hd := walkW_desc c I H nb n k M' hkC e h hC
                have := H.old.ab e.1
                simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
                unfold timeOf
                cases e.2 <;> simp <;> (have := hd.1; omega)
            · exact ihl (fun v hv => hl v (List.mem_cons_of_mem _ hv)) _ e h
        have hgrp : ∀ (l M' : List W), ∀ e ∈ (blkL (inCW I) (blockW c (inCW I) nb) l M').1,
            earlyEv c I e = false := by
          intro l M' e he
          have := blkL_events c (inCW I) nb l M' e he
          simp [earlyEv, this]
        simp only [walkW]
        rw [show ∀ (a : W × Bool) (X Y Z : List (W × Bool)) (b : W × Bool),
            a :: (X ++ Y ++ Z ++ [b]) = [a] ++ X ++ Y ++ Z ++ [b] from fun _ _ _ _ _ => by simp]
        apply sep_none_right
        · apply sep_none_right
          · apply sep_none_right
            · apply sep_early_left
              · intro e he; simp at he; rw [he]
                simp [earlyEv, hq, timeOf, hqy]
              · exact hX1
            · exact hgrp _ _
          · exact hnone_after _ (fun k hk => hk) _
        · intro e he; simp at he; rw [he]
          simp only [earlyEv, hq, timeOf, Bool.not_false, Bool.true_and, decide_eq_false_iff_not, ite_true]
          omega

end LNF.Reducible.DfsDel
