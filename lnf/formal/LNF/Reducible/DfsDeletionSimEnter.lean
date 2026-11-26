module

public import LNF.Reducible.DfsDeletionSimBasic
import LNF.Reducible.DfsDeletionClear

public section

/-! Entry steps (`DFS_DELETION_PROOF.md` 5.2): `dEnter` in its three modes preserves GI.
    * fresh `P`-vertex: the entry is stamped at `ts = p u`;
    * fresh `C`-vertex: stamped, removed from `vc`, and its list cleared by `clearLoop` (whose survivors
      are stale unvisited `C`-kids);
    * resume (an ancestor of `y`): only `vis` changes. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W] {c : Cfg W} {I : WIn W}

/-- the stamped entry of `u` -/
@[expose] def stampIn (u : W) (s : DS W) : DS W :=
  { s with vis := u :: s.vis, pre := upd s.pre u s.ts, rev := updN s.rev s.ts u, ts := s.ts + 1,
           lg := s.lg ++ [(u, false)] }

theorem dEnter_P (c : Cfg W) (u : W) (s : DS W) (h : s.ci0 ≤ s.pre u) (hv : u ∉ s.vc) :
    dEnter c u s = (false, stampIn u s) := by
  unfold dEnter stampIn; simp [h, hv]

/-- the state after entering a `vc` vertex: stamped, removed from `vc`, list cleared -/
@[expose] def enterC (c : Cfg W) (u : W) (s : DS W) : DS W :=
  { stampIn u s with vc := s.vc.filter (fun w => decide (w ≠ u)), tr := clearLoop c u (s.tr.succ u).length 0 s.tr }

theorem dEnter_C (c : Cfg W) (u : W) (s : DS W) (hv : u ∈ s.vc) : dEnter c u s = (true, enterC c u s) := by
  unfold dEnter enterC stampIn; simp [hv]

theorem dEnter_resume (c : Cfg W) (u : W) (s : DS W) (h : ¬ s.ci0 ≤ s.pre u) (hv : u ∉ s.vc) :
    dEnter c u s = (false, { s with vis := u :: s.vis }) := by
  unfold dEnter; simp [h, hv]

theorem dec_lt_succ (x t : Nat) (h : x ≠ t) : decide (x < t + 1) = decide (x < t) := by
  by_cases h1 : x < t
  · simp [h1, show x < t + 1 by omega]
  · simp [h1, show ¬ x < t + 1 by omega]

/-- the clearing loop of `u` edits only `u`'s list (to a sub-list) and the parents of `u`'s kids -/
theorem clearLoop_frame (c : Cfg W) (u : W) (hu : u ≠ c.root) :
    ∀ (k i : Nat) (T : TreeS W),
      (∀ z, z ≠ u → kidsOf c (clearLoop c u k i T) z = kidsOf c T z) ∧
      (∀ w, w ∈ kidsOf c (clearLoop c u k i T) u → w ∈ kidsOf c T u) ∧
      (∀ v, v ∉ kidsOf c T u → (clearLoop c u k i T).pred v = T.pred v) := by
  intro k
  induction k with
  | zero => intro i T; exact ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => rfl⟩
  | succ k ih =>
    intro i T
    unfold clearLoop
    cases hg : (T.succ u)[i]? with
    | none => exact ⟨fun _ _ => rfl, fun _ h => h, fun _ _ => rfl⟩
    | some x =>
      simp only
      have hx : x ∈ kidsOf c T u := by
        have := List.mem_of_getElem? hg
        simpa [kidsOf, hu] using this
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) (removeEdge c T u x)
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rw [h1 z hz, kidsOf_removeEdge]; simp [hz]
      · intro w hw
        have := h2 w hw
        rw [kidsOf_removeEdge] at this
        simp only [ite_true] at this
        exact List.mem_of_mem_erase this
      · intro v hv
        have hv' : v ∉ kidsOf c (removeEdge c T u x) u := by
          intro m
          rw [kidsOf_removeEdge] at m
          simp only [ite_true] at m
          exact hv (List.mem_of_mem_erase m)
        rw [h3 v hv', pred_removeEdge]
        have : v ≠ x := fun e => hv (e ▸ hx)
        simp [this]

section
variable (T : Tgt c I)

/-- a `P`-vertex is never listed under a `C`-vertex -/
theorem P_not_in_C (s : DS W) (H : GI T s) (z v : W) (hz : inCW I z = true) (hv : inCW I v = false)
    (hm : v ∈ kidsOf c s.tr z) : False := by
  have := H.predC v z (H.inv.1.pred z v hm) hz
  rw [hv] at this; exact absurd this (by simp)

/-- an unentered `C`-vertex hanging under its W-parent has only unentered vertices in its list -/
theorem fresh_list (s : DS W) (H : GI T s) (u : W) (hu : inCW I u = true) (hpu : T.p u = s.ts)
    (hpar : s.tr.pred u = some (T.par u)) (w : W) (hw : w ∈ kidsOf c s.tr u) : s.ts < T.p w := by
  have hwC : inCW I w = true := by
    cases h : inCW I w with
    | true => rfl
    | false => exact (P_not_in_C T s H u w hu h hw).elim
  have hpred := H.inv.1.pred u w hw
  have hne : w ≠ u := by
    intro e; subst e
    rw [hpar] at hpred
    have := T.par_in w (T.C_ne_root w hwC)
    rw [Option.some.inj hpred] at this; omega
  by_cases hlt : T.p w < s.ts
  · have := H.cpar w hwC hlt
    rw [hpred] at this
    have hp := Option.some.inj this
    have h2 : T.p (T.par w) < T.p w := (T.par_in w (T.C_ne_root w hwC)).1
    rw [← hp] at h2
    omega
  · have : T.p w ≠ T.p u := fun e => hne (T.p_inj _ _ e)
    omega

end

end LNF.Reducible.DfsDel
