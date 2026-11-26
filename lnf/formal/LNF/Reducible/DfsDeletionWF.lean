module

public import LNF.Reducible.DfsDeletionTree
import LNF.Reducible.DfsDeletionStack

public section

/-! The tree stays well-formed (`TWF`) through the whole deletion traversal, and the virtual root
    never enters `vc`: entry (clearing loop), the graph-frame pull, the exit stamp, the
    pending-child test with `locateNextTrigger`, the child cursor and `dvisit`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem foldl_pick {α : Type u} (f : α → α → α) (hf : ∀ m b, f m b = m ∨ f m b = b) (l : List α) :
    ∀ m, l.foldl f m = m ∨ l.foldl f m ∈ l := by
  induction l with
  | nil => intro m; exact Or.inl rfl
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons]
    rcases ih (f m a) with h | h
    · rcases hf m a with e | e
      · exact Or.inl (h.trans e)
      · exact Or.inr (by rw [h, e]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem minCand_mem (c : Cfg W) (l : List (Nat × W × Nat × W)) (a : Nat × W × Nat × W)
    (h : minCand c l = some a) : a ∈ l := by
  cases l with
  | nil => simp [minCand] at h
  | cons b l =>
    simp only [minCand] at h
    have := Option.some.inj h
    rcases foldl_pick (fun m b' => if candLt c b' m = true then b' else m)
      (fun m b' => by by_cases hh : candLt c b' m = true <;> simp [hh]) l b with e | e
    · rw [← this, e]; exact List.mem_cons_self
    · rw [← this]; exact List.mem_cons_of_mem _ e

theorem cand_mem_vc (c : Cfg W) (s : DS W) (ev : Nat) (p : W) (k t : Nat × W × Nat × W → Nat)
    (a : Nat × W × Nat × W) (h : a ∈ cand c s) : a.2.2.2 ∈ s.vc := by
  unfold cand at h
  obtain ⟨v, hv, e⟩ := List.mem_filterMap.mp h
  obtain ⟨e', _, rfl⟩ := Option.map_eq_some_iff.mp e
  exact hv

theorem locateNext_wf (c : Cfg W) (s : DS W) (h : TWF c s.tr) (hr : c.root ∉ s.vc) :
    TWF c (locateNext c s).tr ∧ (locateNext c s).vc = s.vc := by
  unfold locateNext
  cases hm : minCand c (cand c s) with
  | none => exact ⟨h, rfl⟩
  | some a =>
    obtain ⟨ev, p, pr, t⟩ := a
    have ht : t ∈ s.vc := cand_mem_vc c s ev p (fun _ => 0) (fun _ => 0) _
      (minCand_mem c _ _ hm)
    have htr : t ≠ c.root := fun e => hr (e ▸ ht)
    obtain ⟨q, hq⟩ := h.tot t htr
    simp only [hq]
    exact ⟨relocate_wf c s.tr h q t p (s.rev (ev - 1)) hq, trivial⟩

/-- tree well-formedness plus: the virtual root is never a pending `vc` vertex -/
@[expose] def TInv (c : Cfg W) (s : DS W) : Prop := TWF c s.tr ∧ c.root ∉ s.vc

theorem dEnter_inv (c : Cfg W) (u : W) (s : DS W) (h : TInv c s) : TInv c (dEnter c u s).2 := by
  unfold dEnter
  by_cases hu : u ∈ s.vc
  · have hur : u ≠ c.root := fun e => h.2 (e ▸ hu)
    by_cases hs : s.ci0 ≤ s.pre u <;> simp [hs, hu] <;>
      exact ⟨clearLoop_wf c u hur _ _ _ h.1, fun m => h.2 (List.mem_filter.mp m).1⟩
  · by_cases hs : s.ci0 ≤ s.pre u <;> simp [hs, hu] <;> exact h

theorem dExit_inv (c : Cfg W) (u : W) (s : DS W) (h : TInv c s) : TInv c (dExit u s) := by
  unfold dExit
  by_cases hh : leB (s.post u) s.ci1 = true <;> simp [hh] <;> exact h

theorem dCheck_inv (c : Cfg W) (v : W) (s : DS W) (h : TInv c s) : TInv c (dCheck c v s) := by
  unfold dCheck
  by_cases ht : s.trig = some v
  · rw [if_pos ht]
    by_cases hv : s.vc = []
    · rw [if_pos hv]; exact h
    · rw [if_neg hv]
      have := locateNext_wf c s h.1 h.2
      exact ⟨this.1, by rw [this.2]; exact h.2⟩
  · rw [if_neg ht]; exact h

theorem childPre_inv (c : Cfg W) (g : Bool) (u v : W) (s : DS W) (h : TInv c s)
    (hok : g = true → v ∈ s.vc) : TInv c (childPre c g u v s) := by
  unfold childPre
  cases g with
  | false => exact h
  | true =>
    simp only [ite_true]
    have hvr : v ≠ c.root := fun e => h.2 (e ▸ hok rfl)
    obtain ⟨q, hq⟩ := h.1.tot v hvr
    have hw := pullD_wf c u v q s h.1 hq
    unfold pullD at hw ⊢
    rw [hq] at hw ⊢
    exact ⟨hw, h.2⟩

theorem childOK_vc (s : DS W) (g : Bool) (v : W) (h : childOK s g v = true) : g = true → v ∈ s.vc := by
  intro hg
  subst hg
  unfold childOK at h
  simp only [ite_true] at h
  exact (of_decide_eq_true h).1

theorem dloopF_inv (c : Cfg W) (rec : W → DS W → DS W) (hrec : ∀ v s, TInv c s → TInv c (rec v s))
    (u : W) (g : Bool) : ∀ (k i : Nat) (s : DS W), TInv c s → TInv c (dloopF c rec u g k i s) := by
  intro k
  induction k with
  | zero => intro i s h; exact h
  | succ k ih =>
    intro i s h
    unfold dloopF
    cases hg : (frameKids c g u s)[i]? with
    | none => exact h
    | some v =>
      by_cases hc : childOK s g v = true
      · simp only [hc, ite_true]
        exact ih _ _ (dCheck_inv c v _ (hrec v _ (childPre_inv c g u v s h (childOK_vc s g v hc))))
      · simp only [hc]
        exact ih _ _ h

theorem dvisit_inv (c : Cfg W) : ∀ (n : Nat) (u : W) (s : DS W), TInv c s → TInv c (dvisit c n u s) := by
  intro n
  induction n with
  | zero => intro u s h; exact h
  | succ n ih =>
    intro u s h
    unfold dvisit
    exact dExit_inv c u _ (dloopF_inv c (dvisit c n) ih u _ _ _ _ (dEnter_inv c u s h))

end LNF.Reducible.DfsDel
