module

import LNF.Reducible.DfsDeletionSimKeyC
public import LNF.Reducible.DfsDeletionRelocKids

public section

/-! KEY Steps 5-6, generic part: where `locateNext` puts the trigger.
    * a `p`-sorted list filtered by `f` gains `t` (with `f t = false`) at its `p`-position: in front when
      everything listed is later, otherwise right behind the last earlier element (`insert_front`,
      `insert_after`);
    * the shape of `locateNext`'s tree for a selected `(ev, p, k, t)` (`lnTree`). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- a `p`-sorted list splits at a threshold it avoids -/
theorem sorted_split {α : Type _} (p : α → Nat) (θ : Nat) :
    ∀ L : List α, L.Pairwise (fun x z => p x < p z) → (∀ w ∈ L, p w ≠ θ) →
      L = L.filter (fun w => decide (p w < θ)) ++ L.filter (fun w => decide (θ < p w)) := by
  intro L
  induction L with
  | nil => intro _ _; rfl
  | cons a L ih =>
    intro hs hne
    rw [List.pairwise_cons] at hs
    have ha := hne a List.mem_cons_self
    have ih' := ih hs.2 (fun w hw => hne w (List.mem_cons_of_mem _ hw))
    by_cases h : p a < θ
    · have e1 : (a :: L).filter (fun w => decide (p w < θ)) = a :: L.filter (fun w => decide (p w < θ)) := by
        simp [h]
      have e2 : (a :: L).filter (fun w => decide (θ < p w)) = L.filter (fun w => decide (θ < p w)) := by
        simp [show ¬ θ < p a by omega]
      rw [e1, e2, List.cons_append, ← ih']
    · have e1 : (a :: L).filter (fun w => decide (p w < θ)) = [] :=
        List.filter_eq_nil_iff.mpr (fun w hw => by
          rcases List.mem_cons.mp hw with e | hw
          · subst e; simp; omega
          · have := hs.1 w hw; simp; omega)
      have e2 : (a :: L).filter (fun w => decide (θ < p w)) = a :: L :=
        List.filter_eq_self.mpr (fun w hw => by
          rcases List.mem_cons.mp hw with e | hw
          · subst e; simp; omega
          · have := hs.1 w hw; simp; omega)
      rw [e1, e2]; rfl

/-- the `p`-largest element of a sorted list is its last -/
theorem last_split {α : Type _} (p : α → Nat) (v : α) :
    ∀ L : List α, L.Pairwise (fun x z => p x < p z) → v ∈ L → (∀ w ∈ L, p w ≤ p v) →
      ∃ X, L = X ++ [v] ∧ v ∉ X := by
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons a L ih =>
    intro hs hv hmax
    rw [List.pairwise_cons] at hs
    by_cases hL : L = []
    · subst hL
      rw [List.mem_singleton.mp hv]
      exact ⟨[], rfl, by simp⟩
    · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hL
      have hva : v ∈ L := by
        rcases List.mem_cons.mp hv with e | h
        · exfalso
          have := hs.1 z hz
          have := hmax z (List.mem_cons_of_mem _ hz)
          rw [← e] at *; omega
        · exact h
      obtain ⟨X, hX, hvX⟩ := ih hs.2 hva (fun w hw => hmax w (List.mem_cons_of_mem _ hw))
      have hav : a ≠ v := fun e => by
        have := hs.1 v hva; rw [e] at this; exact Nat.lt_irrefl _ this
      refine ⟨a :: X, by rw [hX]; rfl, ?_⟩
      intro m
      rcases List.mem_cons.mp m with e | m
      · exact hav e.symm
      · exact hvX m

/-- adding `t` to a filter of a sorted list puts it at its `p`-position -/
theorem filter_or_split {α : Type _} [DecidableEq α] (p : α → Nat) (f : α → Bool) (t : α) :
    ∀ K : List α, K.Pairwise (fun x z => p x < p z) → t ∈ K → f t = false →
      K.filter (fun w => f w || decide (w = t)) =
        (K.filter f).filter (fun w => decide (p w < p t)) ++ t :: (K.filter f).filter (fun w => decide (p t < p w)) := by
  intro K
  induction K with
  | nil => intro _ h; simp at h
  | cons a K ih =>
    intro hs ht hf
    rw [List.pairwise_cons] at hs
    by_cases e : a = t
    · subst e
      have h1 : K.filter (fun w => f w || decide (w = a)) = K.filter f :=
        List.filter_congr (fun w hw => by
          have := hs.1 w hw
          have : w ≠ a := fun e => by rw [e] at this; exact Nat.lt_irrefl _ this
          simp [this])
      have h2 : (K.filter f).filter (fun w => decide (p w < p a)) = [] :=
        List.filter_eq_nil_iff.mpr (fun w hw => by
          have := hs.1 w ((List.mem_filter.mp hw).1); simp; omega)
      have h3 : (K.filter f).filter (fun w => decide (p a < p w)) = K.filter f :=
        List.filter_eq_self.mpr (fun w hw => by have := hs.1 w ((List.mem_filter.mp hw).1); simp; omega)
      simp [hf, h1, h2, h3]
    · have htK : t ∈ K := by
        rcases List.mem_cons.mp ht with e' | h
        · exact absurd e'.symm e
        · exact h
      have hat := hs.1 t htK
      have ih' := ih hs.2 htK hf
      cases hfa : f a with
      | true =>
        have l1 : (a :: K).filter (fun w => f w || decide (w = t)) = a :: K.filter (fun w => f w || decide (w = t)) := by
          simp [hfa]
        have l2 : (a :: K).filter f = a :: K.filter f := by simp [hfa]
        rw [l1, l2, ih']
        simp [hat, show ¬ p t < p a by omega]
      | false =>
        have l1 : (a :: K).filter (fun w => f w || decide (w = t)) = K.filter (fun w => f w || decide (w = t)) := by
          simp [hfa, e]
        have l2 : (a :: K).filter f = K.filter f := by simp [hfa]
        rw [l1, l2, ih']

/-- the trigger goes in front when every listed element is later -/
theorem insert_front {α : Type _} [DecidableEq α] (p : α → Nat) (f : α → Bool) (t : α) (K : List α)
    (hs : K.Pairwise (fun x z => p x < p z)) (ht : t ∈ K) (hf : f t = false)
    (hfront : ∀ w ∈ K.filter f, p t < p w) :
    K.filter (fun w => f w || decide (w = t)) = t :: K.filter f := by
  rw [filter_or_split p f t K hs ht hf]
  have h1 : (K.filter f).filter (fun w => decide (p w < p t)) = [] :=
    List.filter_eq_nil_iff.mpr (fun w hw => by have := hfront w hw; simp; omega)
  have h2 : (K.filter f).filter (fun w => decide (p t < p w)) = K.filter f :=
    List.filter_eq_self.mpr (fun w hw => by have := hfront w hw; simp; omega)
  rw [h1, h2]; rfl

/-- otherwise the trigger goes right behind the last earlier element -/
theorem insert_after {α : Type _} [DecidableEq α] (p : α → Nat) (f : α → Bool) (t v : α) (K : List α)
    (hs : K.Pairwise (fun x z => p x < p z)) (hinj : ∀ w ∈ K, p w = p t → w = t) (ht : t ∈ K)
    (hf : f t = false) (hv : v ∈ K.filter f) (hvt : p v < p t)
    (hlast : ∀ w ∈ K.filter f, p w < p t → p w ≤ p v) :
    K.filter (fun w => f w || decide (w = t)) = insAfter (K.filter f) v t := by
  rw [filter_or_split p f t K hs ht hf]
  have hsA : (K.filter f).Pairwise (fun x z => p x < p z) := hs.filter _
  have hne : ∀ w ∈ K.filter f, p w ≠ p t := by
    intro w hw e
    have hwt := hinj w ((List.mem_filter.mp hw).1) e
    rw [hwt] at hw
    rw [(List.mem_filter.mp hw).2] at hf; exact absurd hf (by simp)
  have hsplit := sorted_split p (p t) (K.filter f) hsA hne
  obtain ⟨X, hX, hvX⟩ := last_split p v ((K.filter f).filter (fun w => decide (p w < p t))) (hsA.filter _)
    (List.mem_filter.mpr ⟨hv, by simpa using hvt⟩)
    (fun w hw => hlast w ((List.mem_filter.mp hw).1) (by simpa using (List.mem_filter.mp hw).2))
  have e : K.filter f = X ++ v :: (K.filter f).filter (fun w => decide (p t < p w)) := by
    conv => lhs; rw [hsplit]
    rw [hX, List.append_assoc, List.singleton_append]
  conv => rhs; rw [e]
  rw [insAfter_split X _ v t hvX, hX, List.append_assoc, List.singleton_append]

variable (c : Cfg W)

/-- the tree `locateNext` builds for a selected `(ev, p, _, t)` -/
@[expose] def lnTree (s : DS W) (ev : Nat) (p t : W) : TreeS W :=
  if s.rev (ev - 1) = p then addEdgeFirst c (relocBase c s.tr t) p t
  else addEdgeAfter c (relocBase c s.tr t) p t (s.rev (ev - 1))

/-- where `lca` starts: the previous pass root, or `x` -/
@[expose] def rStart (s : DS W) : W := match s.r with | none => c.x | some r0 => r0

/-- the state `locateNext` produces for a selected `(ev, p, _, t)` -/
@[expose] def lnState (s : DS W) (ev : Nat) (p t : W) : DS W :=
  { s with tr := lnTree c s ev p t, trig := some t, r := some (lca c (lnTree c s ev p t) (rStart c s) p) }

theorem locateNext_lnState (s : DS W) (ev : Nat) (p : W) (k : Nat) (t : W)
    (hm : minCand c (cand c s) = some (ev, p, k, t)) : locateNext c s = lnState c s ev p t := by
  unfold locateNext lnState lnTree relocBase rStart; rw [hm]; rfl

theorem kidsOf_relocBase (T : TreeS W) (t x : W) (h : t ∉ kidsOf c T x) :
    kidsOf c (relocBase c T t) x = kidsOf c T x := by
  unfold relocBase
  cases T.pred t with
  | none => rfl
  | some q =>
    simp only
    rw [kidsOf_removeEdge]
    by_cases e : x = q
    · rw [ite_eq_left e]; exact List.erase_of_not_mem h
    · rw [ite_eq_right e]

theorem kidsOf_relocBase_sub (T : TreeS W) (t x w : W) (h : w ∈ kidsOf c (relocBase c T t) x) :
    w ∈ kidsOf c T x := by
  unfold relocBase at h
  cases hp : T.pred t with
  | none => rw [hp] at h; exact h
  | some q =>
    rw [hp] at h
    simp only at h
    rw [kidsOf_removeEdge] at h
    by_cases e : x = q
    · rw [ite_eq_left e] at h; exact List.mem_of_mem_erase h
    · rw [ite_eq_right e] at h; exact h

theorem kidsOf_relocBase_filter (T : TreeS W) (t x : W) (f : W → Bool) (hf : f t = false) :
    (kidsOf c (relocBase c T t) x).filter f = (kidsOf c T x).filter f := by
  unfold relocBase
  cases T.pred t with
  | none => rfl
  | some q =>
    simp only
    rw [kidsOf_removeEdge]
    by_cases e : x = q
    · rw [ite_eq_left e]; exact filter_erase_false f t hf _
    · rw [ite_eq_right e]

theorem pred_relocBase (T : TreeS W) (t w : W) (h : w ≠ t) : (relocBase c T t).pred w = T.pred w := by
  unfold relocBase
  cases T.pred t with
  | none => rfl
  | some q => simp only; rw [pred_removeEdge]; simp [h]

theorem kidsOf_lnTree_other (s : DS W) (ev : Nat) (p t x : W) (hx : x ≠ p) :
    kidsOf c (lnTree c s ev p t) x = kidsOf c (relocBase c s.tr t) x := by
  unfold lnTree
  by_cases hv : s.rev (ev - 1) = p
  · rw [ite_eq_left hv, kidsOf_addEdgeFirst, ite_eq_right hx]
  · rw [ite_eq_right hv, kidsOf_addEdgeAfter, ite_eq_right hx]

theorem kidsOf_lnTree_p (s : DS W) (ev : Nat) (p t : W) :
    kidsOf c (lnTree c s ev p t) p =
      if s.rev (ev - 1) = p then t :: kidsOf c (relocBase c s.tr t) p
      else insAfter (kidsOf c (relocBase c s.tr t) p) (s.rev (ev - 1)) t := by
  unfold lnTree
  by_cases hv : s.rev (ev - 1) = p
  · rw [ite_eq_left hv, kidsOf_addEdgeFirst, ite_eq_left rfl, ite_eq_left hv]
  · rw [ite_eq_right hv, kidsOf_addEdgeAfter, ite_eq_left rfl, ite_eq_right hv]

theorem pred_lnTree_other (s : DS W) (ev : Nat) (p t w : W) (hw : w ≠ t) :
    (lnTree c s ev p t).pred w = s.tr.pred w := by
  unfold lnTree
  by_cases hv : s.rev (ev - 1) = p
  · rw [ite_eq_left hv, pred_addEdgeFirst]; simp [hw, pred_relocBase c s.tr t w hw]
  · rw [ite_eq_right hv, pred_addEdgeAfter]; simp [hw, pred_relocBase c s.tr t w hw]

/-- the hung trigger's parent is `p` (the root case through the detach) -/
theorem pred_lnTree_t (s : DS W) (ev : Nat) (p t : W) :
    (lnTree c s ev p t).pred t = some p ∨ (p = c.root ∧ (lnTree c s ev p t).pred t = (relocBase c s.tr t).pred t) := by
  by_cases hp : p = c.root
  · right
    refine ⟨hp, ?_⟩
    unfold lnTree
    by_cases hv : s.rev (ev - 1) = p
    · rw [ite_eq_left hv, pred_addEdgeFirst]; simp [hp]
    · rw [ite_eq_right hv, pred_addEdgeAfter]; simp [hp]
  · left
    unfold lnTree
    by_cases hv : s.rev (ev - 1) = p
    · rw [ite_eq_left hv, pred_addEdgeFirst]; simp [hp]
    · rw [ite_eq_right hv, pred_addEdgeAfter]; simp [hp]

/-- after the detach, a detached vertex hangs under the root -/
theorem pred_relocBase_t (T : TreeS W) (t q : W) (h : T.pred t = some q) :
    (relocBase c T t).pred t = if q ≠ c.root then some c.root else some q := by
  unfold relocBase
  rw [h]
  simp only
  rw [pred_removeEdge]
  by_cases hq : q = c.root <;> simp [hq, h]

end LNF.Reducible.DfsDel
