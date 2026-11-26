module

public import LNF.Reducible.DfsDeletionPC
import LNF.Reducible.DfsDeletionSL
import LNF.Reducible.DfsDeletionPredStable
import LNF.Reducible.DfsDeletionStack

public section

/-! The pass root `r` stays an ancestor of `x` outside the deleted block: `locateNext` sets
    `r := lca(r or x, p)`, a vertex on the parent chain of the previous root, and parents of old
    vertices below `c0` are old.  Abstractly: `lca`/`climb` stay inside any parent-closed set. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem climb_closed (c : Cfg W) (T : TreeS W) (path : List W) (Q : W → Prop)
    (hQ : ∀ w, Q w → ∀ p, T.pred w = some p → Q p) :
    ∀ (n : Nat) (w : W), Q w → Q (climb c T path n w) := by
  intro n
  induction n with
  | zero => intro w h; exact h
  | succ n ih =>
    intro w h
    unfold climb
    by_cases hw : w ∈ path ∨ w = c.root
    · rw [if_pos hw]; exact h
    · rw [if_neg hw]
      cases hp : T.pred w with
      | none => exact h
      | some p => exact ih p (hQ w h p hp)

theorem lca_closed (c : Cfg W) (T : TreeS W) (x y : W) (Q : W → Prop)
    (hQ : ∀ w, Q w → ∀ p, T.pred w = some p → Q p) (hx : Q x) : Q (lca c T x y) :=
  climb_closed c T _ Q hQ _ x hx

theorem lca_rq (c : Cfg W) (T : TreeS W) (start q : W) (c0 : Nat) (V0 : W → Prop) (a : W → Nat)
    (hQ : ∀ w, (¬ V0 w ∧ a w < c0) → ∀ p, T.pred w = some p → (¬ V0 p ∧ a p < c0))
    (h : ¬ V0 start ∧ a start < c0) : ¬ V0 (lca c T start q) ∧ a (lca c T start q) < c0 :=
  lca_closed c T start q (fun w => ¬ V0 w ∧ a w < c0) hQ h

/-- the pass-root invariant: below `c0` and outside `V0` -/
@[expose] def RQ (c : Cfg W) (c0 : Nat) (V0 : W → Prop) (a : W → Nat) (s : DS W) : Prop :=
  ∀ r, s.r = some r → ¬ V0 r ∧ a r < c0

theorem locateNext_rq (c : Cfg W) (c0 : Nat) (V0 : W → Prop) (a : W → Nat) (s : DS W)
    (hvc : ∀ w, w ∈ s.vc → V0 w)
    (hCC : ∀ w, ¬ V0 w → a w < c0 → ∀ p, s.tr.pred w = some p → ¬ V0 p ∧ a p < c0)
    (hx : ¬ V0 c.x ∧ a c.x < c0) (h : RQ c c0 V0 a s) : RQ c c0 V0 a (locateNext c s) := by
  intro r hr
  unfold locateNext at hr
  cases hm : minCand c (cand c s) with
  | none => rw [hm] at hr; exact h r hr
  | some m =>
    obtain ⟨ev, q, k, t⟩ := m
    rw [hm] at hr
    simp only [Option.some.injEq] at hr
    have hpred := (locateNext_pred_vc c s).2.2
    unfold locateNext at hpred
    rw [hm] at hpred
    simp only at hpred
    have hstart : ¬ V0 (match s.r with | none => c.x | some r0 => r0) ∧
        a (match s.r with | none => c.x | some r0 => r0) < c0 := by
      cases hs : s.r with
      | none => exact hx
      | some r0 => exact h r0 hs
    rw [← hr]
    refine lca_rq c _ _ _ c0 V0 a ?_ hstart
    intro w hw p hp
    have hnv : w ∉ s.vc := fun m' => hw.1 (hvc w m')
    rw [hpred w hnv] at hp
    exact hCC w hw.1 hw.2 p hp

/-- parents of low non-deleted vertices are low non-deleted (from the old tree and NP) -/
theorem cc_of_np (c : Cfg W) (Told : TreeS W) (a b : W → Nat) (O : OldD c Told a b) (s : DS W)
    (hNP : ∀ w, ¬ Desc a b c.y w → s.tr.pred w = (removeEdge c Told c.x c.y).pred w) :
    ∀ w, ¬ Desc a b c.y w → a w < a c.y → ∀ p, s.tr.pred w = some p →
      ¬ Desc a b c.y p ∧ a p < a c.y := by
  intro w hw hlt p hp
  rw [hNP w hw] at hp
  have hwy : w ≠ c.y := fun e => hw (e ▸ ⟨Nat.le_refl _, Nat.le_refl _⟩)
  rw [pred_removeEdge] at hp
  have hp' : Told.pred w = some p := by
    by_cases hc : c.x ≠ c.root ∧ w = c.y
    · exact absurd hc.2 hwy
    · rw [if_neg hc] at hp; exact hp
  have hk := O.kidIn p w (O.attached w p hp')
  refine ⟨fun hd => hw ⟨by have := hd.1; omega, by have := hd.2; omega⟩, by omega⟩

theorem dEnter_r (c : Cfg W) (u : W) (s : DS W) : (dEnter c u s).2.r = s.r := by
  unfold dEnter
  by_cases h1 : s.ci0 ≤ s.pre u <;> by_cases h2 : u ∈ s.vc <;> simp [h1, h2]

theorem dExit_r (u : W) (s : DS W) : (dExit u s).r = s.r := by
  unfold dExit
  by_cases hh : leB (s.post u) s.ci1 = true <;> simp [hh]

theorem childPre_r (c : Cfg W) (g : Bool) (u v : W) (s : DS W) : (childPre c g u v s).r = s.r := by
  unfold childPre
  cases g with
  | false => simp
  | true => simp only [if_true]; unfold pullD; cases s.tr.pred v <;> rfl

/-- parent-stability of non-`V0` vertices relative to the reference tree -/
@[expose] def NPT (V0 : W → Prop) (T0 : TreeS W) (s : DS W) : Prop :=
  ∀ w, ¬ V0 w → s.tr.pred w = T0.pred w

theorem dCheck_rq (c : Cfg W) (c0 : Nat) (V0 : W → Prop) (a : W → Nat) (v : W) (s : DS W)
    (hvc : ∀ w, w ∈ s.vc → V0 w)
    (hCC : ∀ w, ¬ V0 w → a w < c0 → ∀ p, s.tr.pred w = some p → ¬ V0 p ∧ a p < c0)
    (hx : ¬ V0 c.x ∧ a c.x < c0) (h : RQ c c0 V0 a s) : RQ c c0 V0 a (dCheck c v s) := by
  unfold dCheck
  by_cases ht : s.trig = some v
  · by_cases hv : s.vc = []
    · simp [ht, hv]; exact h
    · simp only [ht, hv, if_true, if_false]
      exact locateNext_rq c c0 V0 a s hvc hCC hx h
  · simp [ht]; exact h

/-- the full bundle: stability of kids/parents plus the pass-root invariant -/
@[expose] def QR (c : Cfg W) (k0 c0 : Nat) (V0 : W → Prop) (a : W → Nat) (T0 : TreeS W) (s : DS W) : Prop :=
  QE c k0 V0 T0 s ∧ NPT V0 T0 s ∧ RQ c c0 V0 a s

theorem dloopF_qr (c : Cfg W) (k0 c0 : Nat) (V0 : W → Prop) (a : W → Nat) (T0 : TreeS W)
    (hCCg : ∀ s : DS W, NPT V0 T0 s → ∀ w, ¬ V0 w → a w < c0 → ∀ p, s.tr.pred w = some p →
      ¬ V0 p ∧ a p < c0)
    (hx : ¬ V0 c.x ∧ a c.x < c0)
    (rec : W → DS W → DS W)
    (hrec : ∀ v s, QR c k0 c0 V0 a T0 s → QR c k0 c0 V0 a T0 (rec v s) ∧ Rel s (rec v s))
    (u : W) (g : Bool) :
    ∀ (k i : Nat) (s : DS W), QR c k0 c0 V0 a T0 s →
      QR c k0 c0 V0 a T0 (dloopF c rec u g k i s) ∧ Rel s (dloopF c rec u g k i s) := by
  intro k
  induction k with
  | zero => intro i s h; exact ⟨h, Rel.refl s⟩
  | succ k ih =>
    intro i s h
    unfold dloopF
    cases hg : (frameKids c g u s)[i]? with
    | none => exact ⟨h, Rel.refl s⟩
    | some v =>
      by_cases hc : childOK s g v = true
      · simp only [hc, ite_true]
        obtain ⟨⟨⟨hT, hB, hK, hV⟩, hE⟩, hN, hR⟩ := h
        have hok := childOK_vc s g v hc
        obtain ⟨h1, r1⟩ := same_br k0 hB (childPre_same c g u v s)
        have hv1 : g = true → V0 v := fun hg' => hV v (hok hg')
        have q1 : QR c k0 c0 V0 a T0 (childPre c g u v s) := by
          refine ⟨⟨⟨childPre_inv c g u v s hT hok, h1, childPre_kv c V0 g u v s hK hv1,
            fun w m => hV w (r1.vc w m)⟩, childPre_eq c V0 T0 g u v s hE hv1⟩, ?_, ?_⟩
          · intro w hw; rw [childPre_np c V0 g u v s hv1 w hw]; exact hN w hw
          · intro r hr; rw [childPre_r] at hr; exact hR r hr
        obtain ⟨q2, r2⟩ := hrec v _ q1
        obtain ⟨⟨⟨gT, gB, gK, gV⟩, gE⟩, gN, gR⟩ := q2
        obtain ⟨h3, r3⟩ := same_br k0 gB (dCheck_same c v (rec v (childPre c g u v s)))
        have q3 : QR c k0 c0 V0 a T0 (dCheck c v (rec v (childPre c g u v s))) := by
          refine ⟨⟨⟨dCheck_inv c v _ gT, h3, dCheck_kv c V0 v _ gK gV,
            fun w m => gV w (r3.vc w m)⟩, dCheck_eq c V0 T0 v _ gE gV⟩, ?_, ?_⟩
          · intro w hw; rw [dCheck_np c V0 v _ gV w hw]; exact gN w hw
          · exact dCheck_rq c c0 V0 a v _ gV (hCCg _ gN) hx gR
        obtain ⟨q4, r4⟩ := ih (i + 1) _ q3
        exact ⟨q4, Rel.trans r1 (Rel.trans r2 (Rel.trans r3 r4))⟩
      · simp only [hc]
        exact ih (i + 1) _ h

theorem dvisit_qr (c : Cfg W) (k0 c0 : Nat) (V0 : W → Prop) (a : W → Nat) (T0 : TreeS W)
    (hCCg : ∀ s : DS W, NPT V0 T0 s → ∀ w, ¬ V0 w → a w < c0 → ∀ p, s.tr.pred w = some p →
      ¬ V0 p ∧ a p < c0)
    (hx : ¬ V0 c.x ∧ a c.x < c0) :
    ∀ (n : Nat) (u : W) (s : DS W), QR c k0 c0 V0 a T0 s →
      QR c k0 c0 V0 a T0 (dvisit c n u s) ∧ Rel s (dvisit c n u s) := by
  intro n
  induction n with
  | zero => intro u s h; exact ⟨h, Rel.refl s⟩
  | succ n ih =>
    intro u s h
    unfold dvisit
    obtain ⟨⟨⟨hT, hB, hK, hV⟩, hE⟩, hN, hR⟩ := h
    obtain ⟨h1, r1, hu⟩ := dEnter_br c k0 u s hB
    have q1 : QR c k0 c0 V0 a T0 (dEnter c u s).2 := by
      refine ⟨⟨⟨dEnter_inv c u s hT, h1, dEnter_kv c V0 u s hK, fun w m => hV w (r1.vc w m)⟩,
        dEnter_eq c V0 T0 u s hE hV⟩, ?_, ?_⟩
      · intro w hw; rw [dEnter_np c V0 u s hT hK hV w hw]; exact hN w hw
      · intro r hr; rw [dEnter_r] at hr; exact hR r hr
    obtain ⟨q2, r2⟩ := dloopF_qr c k0 c0 V0 a T0 hCCg hx (dvisit c n) ih u (dEnter c u s).1 c.bud 0 _ q1
    have hu2 := r2.vis u hu
    obtain ⟨⟨⟨gT, gB, gK, gV⟩, gE⟩, gN, gR⟩ := q2
    obtain ⟨h3, r3⟩ := dExit_br c k0 u _ gB hu2
    refine ⟨⟨⟨⟨dExit_inv c u _ gT, h3, dExit_kv c V0 u _ gK, fun w m => gV w (r3.vc w m)⟩,
      dExit_eq c V0 T0 u _ gE⟩, ?_, ?_⟩, Rel.trans r1 (Rel.trans r2 r3)⟩
    · intro w hw; rw [dExit_np u w]; exact gN w hw
    · intro r hr; rw [dExit_r] at hr; exact gR r hr

end LNF.Reducible.DfsDel
