module

public import LNF.Reducible.DfsDeletionWF

public section

/-! Locality of tree re-hanging: a graph pull only changes the parent of the pulled vertex, and
    `locateNext` only changes the parent of the chosen trigger.  First step of the
    visited-parent-stability argument needed for the deletion fuel bound. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem pullD_pred_other (c : Cfg W) (u v w : W) (s : DS W) (h : w ≠ v) :
    (pullD c u v s).tr.pred w = s.tr.pred w := by
  unfold pullD
  cases hp : s.tr.pred v with
  | none => simp [pred_addEdge, h]
  | some q => simp [pred_addEdge, pred_removeEdge, h]

theorem locateNext_pred_other (c : Cfg W) (s : DS W) :
    ∃ t : W, ∀ w, w ≠ t → (locateNext c s).tr.pred w = s.tr.pred w := by
  unfold locateNext
  cases hm : minCand c (cand c s) with
  | none => exact ⟨c.root, fun w _ => rfl⟩
  | some m =>
    obtain ⟨ev, p, k, t⟩ := m
    refine ⟨t, fun w hw => ?_⟩
    simp only
    cases hp : s.tr.pred t with
    | none =>
      by_cases hv : s.rev (ev - 1) = p
      · simp [hv, pred_addEdgeFirst, hw]
      · simp [hv, pred_addEdgeAfter, hw]
    | some q =>
      by_cases hv : s.rev (ev - 1) = p
      · simp [hv, pred_addEdgeFirst, pred_removeEdge, hw]
      · simp [hv, pred_addEdgeAfter, pred_removeEdge, hw]

/-- the changed vertex of `locateNext` is the new trigger, a pending `vc` member; `vc` is untouched -/
theorem locateNext_trig (c : Cfg W) (s : DS W) :
    (locateNext c s).vc = s.vc ∧
    ((locateNext c s).trig = s.trig ∨ ∃ t, (locateNext c s).trig = some t ∧ t ∈ s.vc ∧
      ∀ w, w ≠ t → (locateNext c s).tr.pred w = s.tr.pred w) := by
  unfold locateNext
  cases hm : minCand c (cand c s) with
  | none => exact ⟨rfl, Or.inl rfl⟩
  | some m =>
    obtain ⟨ev, p, k, t⟩ := m
    have hmem := cand_mem_vc c s ev p (fun _ => 0) (fun _ => 0) (ev, p, k, t) (minCand_mem c _ _ hm)
    refine ⟨rfl, Or.inr ⟨t, rfl, hmem, fun w hw => ?_⟩⟩
    simp only
    cases hp : s.tr.pred t with
    | none =>
      by_cases hv : s.rev (ev - 1) = p
      · simp [hv, pred_addEdgeFirst, hw]
      · simp [hv, pred_addEdgeAfter, hw]
    | some q =>
      by_cases hv : s.rev (ev - 1) = p
      · simp [hv, pred_addEdgeFirst, pred_removeEdge, hw]
      · simp [hv, pred_addEdgeAfter, pred_removeEdge, hw]

theorem succ_removeEdge_sub (c : Cfg W) (T : TreeS W) (u x w : W)
    (h : w ∈ (removeEdge c T u x).succ u) : w ∈ T.succ u := by
  unfold removeEdge at h
  by_cases hu : u = c.root
  · simp [hu] at h
    simpa [hu] using h
  · simp only [hu, if_false, upd, if_true] at h
    exact List.mem_of_mem_erase h

/-- the clearing loop of a graph frame only re-parents members of the frame's original kid list -/
theorem clearLoop_pred_other (c : Cfg W) (u : W) :
    ∀ (k i : Nat) (T : TreeS W) (w : W), w ∉ T.succ u →
      (clearLoop c u k i T).pred w = T.pred w := by
  intro k
  induction k with
  | zero => intro i T w _; rfl
  | succ k ih =>
    intro i T w hw
    unfold clearLoop
    cases hx : (T.succ u)[i]? with
    | none => rfl
    | some x =>
      simp only
      have hwx : w ≠ x := fun e => hw (e ▸ List.mem_of_getElem? hx)
      have hw' : w ∉ (removeEdge c T u x).succ u := fun m => hw (succ_removeEdge_sub c T u x w m)
      rw [ih (i + 1) _ w hw', pred_removeEdge]
      simp [hwx]

/-- every parent the clearing loop writes is the virtual root -/
theorem clearLoop_pred_cases (c : Cfg W) (u : W) :
    ∀ (k i : Nat) (T : TreeS W) (w : W),
      (clearLoop c u k i T).pred w = T.pred w ∨ (clearLoop c u k i T).pred w = some c.root := by
  intro k
  induction k with
  | zero => intro i T w; exact Or.inl rfl
  | succ k ih =>
    intro i T w
    unfold clearLoop
    cases hx : (T.succ u)[i]? with
    | none => exact Or.inl rfl
    | some x =>
      simp only
      rcases ih (i + 1) (removeEdge c T u x) w with h | h
      · rw [h, pred_removeEdge]
        by_cases hc : u ≠ c.root ∧ w = x
        · exact Or.inr (by simp [hc])
        · exact Or.inl (by simp [hc])
      · exact Or.inr h

/-- `locateNext` only re-parents pending `vc` vertices, and leaves `vis`/`vc` alone -/
theorem locateNext_pred_vc (c : Cfg W) (s : DS W) :
    (locateNext c s).vis = s.vis ∧ (locateNext c s).vc = s.vc ∧
    ∀ w, w ∉ s.vc → (locateNext c s).tr.pred w = s.tr.pred w := by
  unfold locateNext
  cases hm : minCand c (cand c s) with
  | none => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | some m =>
    obtain ⟨ev, p, k, t⟩ := m
    have hmem := cand_mem_vc c s ev p (fun _ => 0) (fun _ => 0) (ev, p, k, t) (minCand_mem c _ _ hm)
    refine ⟨rfl, rfl, fun w hw => ?_⟩
    have hwt : w ≠ t := fun e => hw (e ▸ hmem)
    simp only
    cases hp : s.tr.pred t with
    | none =>
      by_cases hv : s.rev (ev - 1) = p
      · simp [hv, pred_addEdgeFirst, hwt]
      · simp [hv, pred_addEdgeAfter, hwt]
    | some q =>
      by_cases hv : s.rev (ev - 1) = p
      · simp [hv, pred_addEdgeFirst, pred_removeEdge, hwt]
      · simp [hv, pred_addEdgeAfter, pred_removeEdge, hwt]

end LNF.Reducible.DfsDel
