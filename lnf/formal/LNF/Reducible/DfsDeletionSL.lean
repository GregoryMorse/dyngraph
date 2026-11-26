module

public import LNF.Reducible.DfsDeletionNP
import LNF.Reducible.DfsDeletionStack

public section

/-! SL: the non-`V0` part of every kid list never changes (EQ): relocations and pulls only insert or
    remove `V0` vertices, so the traversal order of the old vertices outside the deleted subtree is
    the old order. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

open Classical

universe u
variable {W : Type u} [DecidableEq W]

theorem filter_erase_not (f : W → Bool) (v : W) (hv : f v = false) :
    ∀ l : List W, (l.erase v).filter f = l.filter f := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = v
    · subst h; simp [hv]
    · simp [List.erase_cons, h, List.filter_cons, ih]

theorem filter_insAfter_not (f : W → Bool) (v y : W) (hy : f y = false) :
    ∀ l : List W, (insAfter l v y).filter f = l.filter f := by
  intro l
  induction l with
  | nil => simp [insAfter, hy]
  | cons a l ih =>
    by_cases h : a = v
    · simp [insAfter, h, List.filter_cons, hy]
    · simp [insAfter, h, List.filter_cons, ih]

/-- the non-`V0` kids of a non-`V0` vertex agree with the reference tree `T0` -/
@[expose] def EQ (c : Cfg W) (V0 : W → Prop) (T0 T : TreeS W) : Prop :=
  ∀ p, ¬ V0 p → (kidsOf c T p).filter (fun w => decide (¬ V0 w)) =
    (kidsOf c T0 p).filter (fun w => decide (¬ V0 w))

theorem clearLoop_kids_other (c : Cfg W) (u p : W) (hp : p ≠ u) :
    ∀ (k i : Nat) (T : TreeS W), kidsOf c (clearLoop c u k i T) p = kidsOf c T p := by
  intro k
  induction k with
  | zero => intro i T; rfl
  | succ k ih =>
    intro i T
    unfold clearLoop
    cases hx : (T.succ u)[i]? with
    | none => rfl
    | some x =>
      simp only
      rw [ih, kidsOf_removeEdge, if_neg hp]

theorem dEnter_eq (c : Cfg W) (V0 : W → Prop) (T0 : TreeS W) (u : W) (s : DS W)
    (h : EQ c V0 T0 s.tr) (hv : ∀ w, w ∈ s.vc → V0 w) : EQ c V0 T0 (dEnter c u s).2.tr := by
  rcases dEnter_tr c u s with e | ⟨e, hu⟩
  · rw [e]; exact h
  · rw [e]
    intro p hp
    have hpu : p ≠ u := fun r => hp (r ▸ hv u hu)
    rw [clearLoop_kids_other c u p hpu]
    exact h p hp

theorem childPre_eq (c : Cfg W) (V0 : W → Prop) (T0 : TreeS W) (g : Bool) (u v : W) (s : DS W)
    (h : EQ c V0 T0 s.tr) (hv : g = true → V0 v) : EQ c V0 T0 (childPre c g u v s).tr := by
  unfold childPre
  cases g with
  | false => simpa using h
  | true =>
    simp only [if_true]
    have hf : (fun w => decide (¬ V0 w)) v = false := by simp [hv rfl]
    intro p hp
    rw [← h p hp]
    unfold pullD
    cases hq : s.tr.pred v with
    | none =>
      simp only [kidsOf_addEdge]
      by_cases hpu : p = u
      · rw [if_pos hpu, List.filter_append]; simp [hv rfl]
      · rw [if_neg hpu]
    | some q =>
      simp only [kidsOf_addEdge, kidsOf_removeEdge]
      by_cases hpu : p = u
      · rw [if_pos hpu, List.filter_append]
        by_cases hpq : p = q
        · rw [if_pos hpq, filter_erase_not _ v hf]; simp [hv rfl]
        · rw [if_neg hpq]; simp [hv rfl]
      · rw [if_neg hpu]
        by_cases hpq : p = q
        · rw [if_pos hpq, filter_erase_not _ v hf]
        · rw [if_neg hpq]

theorem fe (V0 : W → Prop) (v : W) (hv : V0 v) (l : List W) :
    (l.erase v).filter (fun w => decide (¬ V0 w)) = l.filter (fun w => decide (¬ V0 w)) :=
  filter_erase_not _ v (by simp [hv]) l

theorem fi (V0 : W → Prop) (v y : W) (hy : V0 y) (l : List W) :
    (insAfter l v y).filter (fun w => decide (¬ V0 w)) = l.filter (fun w => decide (¬ V0 w)) :=
  filter_insAfter_not _ v y (by simp [hy]) l

theorem fe2 (V0 : W → Prop) (v : W) (hv : V0 v) (l : List W) :
    (l.erase v).filter (fun w => !decide (V0 w)) = l.filter (fun w => !decide (V0 w)) := by
  have := fe V0 v hv l
  simpa using this

theorem fi2 (V0 : W → Prop) (v y : W) (hy : V0 y) (l : List W) :
    (insAfter l v y).filter (fun w => !decide (V0 w)) = l.filter (fun w => !decide (V0 w)) := by
  have := fi V0 v y hy l
  simpa using this

theorem locateNext_eq (c : Cfg W) (V0 : W → Prop) (T0 : TreeS W) (s : DS W)
    (h : EQ c V0 T0 s.tr) (hvc : ∀ w, w ∈ s.vc → V0 w) : EQ c V0 T0 (locateNext c s).tr := by
  unfold locateNext
  cases hm : minCand c (cand c s) with
  | none => simpa using h
  | some m =>
    obtain ⟨ev, q, k, t⟩ := m
    have hmem := cand_mem_vc c s ev q (fun _ => 0) (fun _ => 0) (ev, q, k, t) (minCand_mem c _ _ hm)
    have hVt : V0 t := hvc t hmem
    intro p hp
    rw [← h p hp]
    simp only
    cases hq : s.tr.pred t with
    | none =>
      by_cases hvv : s.rev (ev - 1) = q <;> by_cases hpq : p = q <;>
        simp [hvv, hpq, kidsOf_addEdgeFirst, kidsOf_addEdgeAfter, fi2 V0 _ t hVt, List.filter_cons, hVt]
    | some q0 =>
      by_cases hvv : s.rev (ev - 1) = q <;> by_cases hpq : p = q <;> by_cases hp0 : p = q0 <;>
        (try subst hpq) <;> (try subst hp0) <;>
        simp [hvv, kidsOf_addEdgeFirst, kidsOf_addEdgeAfter, kidsOf_removeEdge,
          fi2 V0 _ t hVt, fe2 V0 t hVt, List.filter_cons, hVt, *]

theorem dCheck_eq (c : Cfg W) (V0 : W → Prop) (T0 : TreeS W) (v : W) (s : DS W)
    (h : EQ c V0 T0 s.tr) (hvc : ∀ w, w ∈ s.vc → V0 w) : EQ c V0 T0 (dCheck c v s).tr := by
  unfold dCheck
  by_cases ht : s.trig = some v
  · by_cases hv : s.vc = []
    · simp [ht, hv]; exact h
    · simp only [ht, hv, if_true, if_false]
      exact locateNext_eq c V0 T0 s h hvc
  · simp [ht]; exact h

theorem dExit_eq (c : Cfg W) (V0 : W → Prop) (T0 : TreeS W) (u : W) (s : DS W)
    (h : EQ c V0 T0 s.tr) : EQ c V0 T0 (dExit u s).tr := by
  unfold dExit
  by_cases hh : leB (s.post u) s.ci1 = true <;> simp [hh] <;> exact h

/-- invariant bundle with the reference-list equality -/
@[expose] def QE (c : Cfg W) (k0 : Nat) (V0 : W → Prop) (T0 : TreeS W) (s : DS W) : Prop :=
  QP c k0 V0 s ∧ EQ c V0 T0 s.tr

theorem dloopF_eq (c : Cfg W) (k0 : Nat) (V0 : W → Prop) (T0 : TreeS W) (rec : W → DS W → DS W)
    (hrec : ∀ v s, QE c k0 V0 T0 s → QE c k0 V0 T0 (rec v s) ∧ Rel s (rec v s))
    (u : W) (g : Bool) :
    ∀ (k i : Nat) (s : DS W), QE c k0 V0 T0 s →
      QE c k0 V0 T0 (dloopF c rec u g k i s) ∧ Rel s (dloopF c rec u g k i s) := by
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
        obtain ⟨⟨hT, hB, hK, hV⟩, hE⟩ := h
        have hok := childOK_vc s g v hc
        obtain ⟨h1, r1⟩ := same_br k0 hB (childPre_same c g u v s)
        have q1 : QE c k0 V0 T0 (childPre c g u v s) :=
          ⟨⟨childPre_inv c g u v s hT hok, h1,
            childPre_kv c V0 g u v s hK (fun hg' => hV v (hok hg')), fun w m => hV w (r1.vc w m)⟩,
            childPre_eq c V0 T0 g u v s hE (fun hg' => hV v (hok hg'))⟩
        obtain ⟨q2, r2⟩ := hrec v _ q1
        obtain ⟨⟨gT, gB, gK, gV⟩, gE⟩ := q2
        obtain ⟨h3, r3⟩ := same_br k0 gB (dCheck_same c v (rec v (childPre c g u v s)))
        have q3 : QE c k0 V0 T0 (dCheck c v (rec v (childPre c g u v s))) :=
          ⟨⟨dCheck_inv c v _ gT, h3, dCheck_kv c V0 v _ gK gV, fun w m => gV w (r3.vc w m)⟩,
            dCheck_eq c V0 T0 v _ gE gV⟩
        obtain ⟨q4, r4⟩ := ih (i + 1) _ q3
        exact ⟨q4, Rel.trans r1 (Rel.trans r2 (Rel.trans r3 r4))⟩
      · simp only [hc]
        exact ih (i + 1) _ h

theorem dvisit_eq (c : Cfg W) (k0 : Nat) (V0 : W → Prop) (T0 : TreeS W) :
    ∀ (n : Nat) (u : W) (s : DS W), QE c k0 V0 T0 s →
      QE c k0 V0 T0 (dvisit c n u s) ∧ Rel s (dvisit c n u s) := by
  intro n
  induction n with
  | zero => intro u s h; exact ⟨h, Rel.refl s⟩
  | succ n ih =>
    intro u s h
    unfold dvisit
    obtain ⟨⟨hT, hB, hK, hV⟩, hE⟩ := h
    obtain ⟨h1, r1, hu⟩ := dEnter_br c k0 u s hB
    have q1 : QE c k0 V0 T0 (dEnter c u s).2 :=
      ⟨⟨dEnter_inv c u s hT, h1, dEnter_kv c V0 u s hK, fun w m => hV w (r1.vc w m)⟩,
        dEnter_eq c V0 T0 u s hE hV⟩
    obtain ⟨q2, r2⟩ := dloopF_eq c k0 V0 T0 (dvisit c n) ih u (dEnter c u s).1 c.bud 0 _ q1
    have hu2 := r2.vis u hu
    obtain ⟨⟨gT, gB, gK, gV⟩, gE⟩ := q2
    obtain ⟨h3, r3⟩ := dExit_br c k0 u _ gB hu2
    exact ⟨⟨⟨dExit_inv c u _ gT, h3, dExit_kv c V0 u _ gK, fun w m => gV w (r3.vc w m)⟩,
      dExit_eq c V0 T0 u _ gE⟩, Rel.trans r1 (Rel.trans r2 r3)⟩

end LNF.Reducible.DfsDel
