module

public import LNF.Reducible.DfsDeletionRun
import LNF.Reducible.DfsDeletionPredStable
import LNF.Reducible.DfsDeletionStack

public section

/-! Non-`vc0` vertices keep their tree parent for the whole run (NP), because the closed set `V0`
    (the initial `subTree(y)`) is closed under tree children (KV): every re-hanging moves a pending
    `vc` vertex, and the clearing loop only touches kids of an entered `vc` vertex. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- the kids of a `V0` vertex are in `V0` -/
@[expose] def KV (c : Cfg W) (V0 : W → Prop) (T : TreeS W) : Prop :=
  ∀ p, V0 p → ∀ v, v ∈ kidsOf c T p → V0 v

theorem kidsOf_clearLoop_sub (c : Cfg W) (u : W) :
    ∀ (k i : Nat) (T : TreeS W) (p v : W), v ∈ kidsOf c (clearLoop c u k i T) p → v ∈ kidsOf c T p := by
  intro k
  induction k with
  | zero => intro i T p v h; exact h
  | succ k ih =>
    intro i T p v h
    unfold clearLoop at h
    cases hx : (T.succ u)[i]? with
    | none => rw [hx] at h; exact h
    | some x =>
      rw [hx] at h
      have h2 := ih (i + 1) _ p v h
      rw [kidsOf_removeEdge] at h2
      by_cases hp : p = u
      · rw [if_pos hp] at h2; exact List.mem_of_mem_erase h2
      · rw [if_neg hp] at h2; exact h2

theorem pullD_kids (c : Cfg W) (u v : W) (s : DS W) (p z : W)
    (h : z ∈ kidsOf c (pullD c u v s).tr p) : z ∈ kidsOf c s.tr p ∨ z = v := by
  unfold pullD at h
  cases hq : s.tr.pred v with
  | none =>
    rw [hq] at h
    simp only [kidsOf_addEdge] at h
    by_cases hp : p = u
    · rw [if_pos hp] at h
      rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa using h)
    · rw [if_neg hp] at h; exact Or.inl h
  | some q =>
    rw [hq] at h
    simp only [kidsOf_addEdge, kidsOf_removeEdge] at h
    by_cases hp : p = u
    · rw [if_pos hp] at h
      rcases List.mem_append.mp h with h | h
      · by_cases hpq : p = q
        · rw [if_pos hpq] at h; exact Or.inl (List.mem_of_mem_erase h)
        · rw [if_neg hpq] at h; exact Or.inl h
      · exact Or.inr (by simpa using h)
    · rw [if_neg hp] at h
      by_cases hpq : p = q
      · rw [if_pos hpq] at h; exact Or.inl (List.mem_of_mem_erase h)
      · rw [if_neg hpq] at h; exact Or.inl h

theorem locateNext_kids (c : Cfg W) (s : DS W) (p z : W)
    (h : z ∈ kidsOf c (locateNext c s).tr p) : z ∈ kidsOf c s.tr p ∨ z ∈ s.vc := by
  unfold locateNext at h
  cases hm : minCand c (cand c s) with
  | none => rw [hm] at h; exact Or.inl h
  | some m =>
    obtain ⟨ev, q, k, t⟩ := m
    have hmem := cand_mem_vc c s ev q (fun _ => 0) (fun _ => 0) (ev, q, k, t) (minCand_mem c _ _ hm)
    rw [hm] at h
    simp only at h hmem
    cases hq : s.tr.pred t with
    | none =>
      rw [hq] at h
      by_cases hv : s.rev (ev - 1) = q
      · simp only [hv, if_true, kidsOf_addEdgeFirst] at h
        by_cases hp : p = q
        · rw [if_pos hp] at h
          rcases List.mem_cons.mp h with h | h
          · exact Or.inr (h ▸ hmem)
          · exact Or.inl h
        · rw [if_neg hp] at h; exact Or.inl h
      · simp only [hv, if_false, kidsOf_addEdgeAfter] at h
        by_cases hp : p = q
        · rw [if_pos hp] at h
          rcases (insAfter_mem _ _ _ _).mp h with h | h
          · exact Or.inl h
          · exact Or.inr (h ▸ hmem)
        · rw [if_neg hp] at h; exact Or.inl h
    | some q0 =>
      rw [hq] at h
      by_cases hv : s.rev (ev - 1) = q
      · simp only [hv, if_true, kidsOf_addEdgeFirst, kidsOf_removeEdge] at h
        by_cases hp : p = q
        · rw [if_pos hp] at h
          rcases List.mem_cons.mp h with h | h
          · exact Or.inr (h ▸ hmem)
          · by_cases hp0 : p = q0
            · rw [if_pos hp0] at h; exact Or.inl (List.mem_of_mem_erase h)
            · rw [if_neg hp0] at h; exact Or.inl h
        · rw [if_neg hp] at h
          by_cases hp0 : p = q0
          · rw [if_pos hp0] at h; exact Or.inl (List.mem_of_mem_erase h)
          · rw [if_neg hp0] at h; exact Or.inl h
      · simp only [hv, if_false, kidsOf_addEdgeAfter, kidsOf_removeEdge] at h
        by_cases hp : p = q
        · rw [if_pos hp] at h
          rcases (insAfter_mem _ _ _ _).mp h with h | h
          · by_cases hp0 : p = q0
            · rw [if_pos hp0] at h; exact Or.inl (List.mem_of_mem_erase h)
            · rw [if_neg hp0] at h; exact Or.inl h
          · exact Or.inr (h ▸ hmem)
        · rw [if_neg hp] at h
          by_cases hp0 : p = q0
          · rw [if_pos hp0] at h; exact Or.inl (List.mem_of_mem_erase h)
          · rw [if_neg hp0] at h; exact Or.inl h

theorem dEnter_tr (c : Cfg W) (u : W) (s : DS W) :
    (dEnter c u s).2.tr = s.tr ∨
    ((dEnter c u s).2.tr = clearLoop c u (s.tr.succ u).length 0 s.tr ∧ u ∈ s.vc) := by
  unfold dEnter
  by_cases h1 : s.ci0 ≤ s.pre u <;> by_cases h2 : u ∈ s.vc <;> simp [h1, h2]

theorem dEnter_kv (c : Cfg W) (V0 : W → Prop) (u : W) (s : DS W) (h : KV c V0 s.tr) :
    KV c V0 (dEnter c u s).2.tr := by
  rcases dEnter_tr c u s with e | ⟨e, _⟩
  · rw [e]; exact h
  · rw [e]; intro p hp v hv
    exact h p hp v (kidsOf_clearLoop_sub c u _ _ _ p v hv)

theorem childPre_kv (c : Cfg W) (V0 : W → Prop) (g : Bool) (u v : W) (s : DS W)
    (h : KV c V0 s.tr) (hv : g = true → V0 v) : KV c V0 (childPre c g u v s).tr := by
  unfold childPre
  cases g with
  | false => simpa using h
  | true =>
    simp only [if_true]
    intro p hp z hz
    rcases pullD_kids c u v s p z hz with h1 | h1
    · exact h p hp z h1
    · exact h1 ▸ hv rfl

theorem dCheck_kv (c : Cfg W) (V0 : W → Prop) (v : W) (s : DS W) (h : KV c V0 s.tr)
    (hvc : ∀ w, w ∈ s.vc → V0 w) : KV c V0 (dCheck c v s).tr := by
  unfold dCheck
  by_cases ht : s.trig = some v
  · by_cases hv : s.vc = []
    · simp [ht, hv]; exact h
    · simp only [ht, hv, if_true, if_false]
      intro p hp z hz
      rcases locateNext_kids c s p z hz with h1 | h1
      · exact h p hp z h1
      · exact hvc z h1
  · simp [ht]; exact h

theorem dExit_kv (c : Cfg W) (V0 : W → Prop) (u : W) (s : DS W) (h : KV c V0 s.tr) :
    KV c V0 (dExit u s).tr := by
  unfold dExit
  by_cases hh : leB (s.post u) s.ci1 = true <;> simp [hh] <;> exact h

/-- the bundled invariant for the parent-stability argument -/
@[expose] def QP (c : Cfg W) (k0 : Nat) (V0 : W → Prop) (s : DS W) : Prop :=
  TInv c s ∧ B0 k0 s ∧ KV c V0 s.tr ∧ ∀ w, w ∈ s.vc → V0 w

theorem dEnter_np (c : Cfg W) (V0 : W → Prop) (u : W) (s : DS W) (hT : TInv c s)
    (hK : KV c V0 s.tr) (hv : ∀ w, w ∈ s.vc → V0 w) :
    ∀ w, ¬ V0 w → (dEnter c u s).2.tr.pred w = s.tr.pred w := by
  intro w hw
  rcases dEnter_tr c u s with e | ⟨e, hu⟩
  · rw [e]
  · rw [e]
    have hur : u ≠ c.root := fun r => hT.2 (r ▸ hu)
    refine clearLoop_pred_other c u _ _ s.tr w ?_
    intro hm
    have : w ∈ kidsOf c s.tr u := by unfold kidsOf; rw [if_neg hur]; exact hm
    exact hw (hK u (hv u hu) w this)

theorem childPre_np (c : Cfg W) (V0 : W → Prop) (g : Bool) (u v : W) (s : DS W)
    (hv : g = true → V0 v) :
    ∀ w, ¬ V0 w → (childPre c g u v s).tr.pred w = s.tr.pred w := by
  intro w hw
  unfold childPre
  cases g with
  | false => simp
  | true =>
    simp only [if_true]
    exact pullD_pred_other c u v w s (fun e => hw (e ▸ hv rfl))

theorem dCheck_np (c : Cfg W) (V0 : W → Prop) (v : W) (s : DS W) (hvc : ∀ w, w ∈ s.vc → V0 w) :
    ∀ w, ¬ V0 w → (dCheck c v s).tr.pred w = s.tr.pred w := by
  intro w hw
  unfold dCheck
  by_cases ht : s.trig = some v
  · by_cases hv : s.vc = []
    · simp [ht, hv]
    · simp only [ht, hv, if_true, if_false]
      exact (locateNext_pred_vc c s).2.2 w (fun m => hw (hvc w m))
  · simp [ht]

theorem dExit_np (u w : W) (s : DS W) : (dExit u s).tr.pred w = s.tr.pred w := by
  unfold dExit
  by_cases hh : leB (s.post u) s.ci1 = true <;> simp [hh]

theorem dloopF_np (c : Cfg W) (k0 : Nat) (V0 : W → Prop) (rec : W → DS W → DS W)
    (hrec : ∀ v s, QP c k0 V0 s → QP c k0 V0 (rec v s) ∧ Rel s (rec v s) ∧
      ∀ w, ¬ V0 w → (rec v s).tr.pred w = s.tr.pred w)
    (u : W) (g : Bool) :
    ∀ (k i : Nat) (s : DS W), QP c k0 V0 s →
      QP c k0 V0 (dloopF c rec u g k i s) ∧ Rel s (dloopF c rec u g k i s) ∧
      ∀ w, ¬ V0 w → (dloopF c rec u g k i s).tr.pred w = s.tr.pred w := by
  intro k
  induction k with
  | zero => intro i s h; exact ⟨h, Rel.refl s, fun _ _ => rfl⟩
  | succ k ih =>
    intro i s h
    unfold dloopF
    cases hg : (frameKids c g u s)[i]? with
    | none => exact ⟨h, Rel.refl s, fun _ _ => rfl⟩
    | some v =>
      by_cases hc : childOK s g v = true
      · simp only [hc, ite_true]
        obtain ⟨hT, hB, hK, hV⟩ := h
        have hok := childOK_vc s g v hc
        obtain ⟨h1, r1⟩ := same_br k0 hB (childPre_same c g u v s)
        have q1 : QP c k0 V0 (childPre c g u v s) :=
          ⟨childPre_inv c g u v s hT hok, h1, childPre_kv c V0 g u v s hK (fun hg' => hV v (hok hg')),
            fun w m => hV w (r1.vc w m)⟩
        obtain ⟨q2, r2, p2⟩ := hrec v _ q1
        obtain ⟨gT, gB, gK, gV⟩ := q2
        obtain ⟨h3, r3⟩ := same_br k0 gB (dCheck_same c v (rec v (childPre c g u v s)))
        have q3 : QP c k0 V0 (dCheck c v (rec v (childPre c g u v s))) :=
          ⟨dCheck_inv c v _ gT, h3, dCheck_kv c V0 v _ gK gV, fun w m => gV w (r3.vc w m)⟩
        obtain ⟨q4, r4, p4⟩ := ih (i + 1) _ q3
        refine ⟨q4, Rel.trans r1 (Rel.trans r2 (Rel.trans r3 r4)), fun w hw => ?_⟩
        rw [p4 w hw, dCheck_np c V0 v _ gV w hw, p2 w hw, childPre_np c V0 g u v s
          (fun hg' => hV v (hok hg')) w hw]
      · simp only [hc]
        exact ih (i + 1) _ h

theorem dvisit_np (c : Cfg W) (k0 : Nat) (V0 : W → Prop) :
    ∀ (n : Nat) (u : W) (s : DS W), QP c k0 V0 s →
      QP c k0 V0 (dvisit c n u s) ∧ Rel s (dvisit c n u s) ∧
      ∀ w, ¬ V0 w → (dvisit c n u s).tr.pred w = s.tr.pred w := by
  intro n
  induction n with
  | zero => intro u s h; exact ⟨h, Rel.refl s, fun _ _ => rfl⟩
  | succ n ih =>
    intro u s h
    unfold dvisit
    obtain ⟨hT, hB, hK, hV⟩ := h
    obtain ⟨h1, r1, hu⟩ := dEnter_br c k0 u s hB
    have e1 := dEnter_np c V0 u s hT hK hV
    have q1 : QP c k0 V0 (dEnter c u s).2 :=
      ⟨dEnter_inv c u s hT, h1, dEnter_kv c V0 u s hK, fun w m => hV w (r1.vc w m)⟩
    obtain ⟨q2, r2, p2⟩ := dloopF_np c k0 V0 (dvisit c n) ih u (dEnter c u s).1 c.bud 0 _ q1
    have hu2 := r2.vis u hu
    obtain ⟨gT, gB, gK, gV⟩ := q2
    obtain ⟨h3, r3⟩ := dExit_br c k0 u _ gB hu2
    exact ⟨⟨dExit_inv c u _ gT, h3, dExit_kv c V0 u _ gK, fun w m => gV w (r3.vc w m)⟩,
      Rel.trans r1 (Rel.trans r2 r3), fun w hw => by
        rw [dExit_np, p2 w hw, e1 w hw]⟩

end LNF.Reducible.DfsDel
