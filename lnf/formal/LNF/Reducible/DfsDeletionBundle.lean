module

import LNF.Reducible.DfsDeletionStart
public import LNF.Reducible.DfsDeletionRoot
import LNF.Reducible.DfsDeletionPredStable

public section

/-! The starting state of a deletion satisfies the full stability bundle `QR`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem delInit_qr (c : Cfg W) (s s1 : DS W) (O : OldD c s.tr s.pre s.post)
    (hx : s.tr.pred c.y = some c.x) (hy : c.y ≠ c.root) (hb : sz s.pre s.post c.y ≤ c.wbud)
    (h : delInit c s = some s1) :
    QR c (s.pre c.y) (s.pre c.y) (fun w => Desc s.pre s.post c.y w) s.pre
      (removeEdge c s.tr c.x c.y) s1 := by
  have hqe := delInit_qe c s s1 O hx hy hb h
  obtain ⟨hB, hT, hvc, _⟩ := delInit_facts c s s1 O hx hy hb h
  have hmem : c.y ∈ kidsOf c s.tr c.x := O.attached c.y c.x hx
  have hk := O.kidIn c.x c.y hmem
  have hxlow : ¬ Desc s.pre s.post c.y c.x ∧ s.pre c.x < s.pre c.y :=
    ⟨fun hd => by have := hd.1; omega, hk.1⟩
  unfold delInit at h
  rw [if_pos hx] at h
  injection h with h
  have key : ∀ s0 : DS W, s0.tr = removeEdge c s.tr c.x c.y →
      s0.vc = subTree c (removeEdge c s.tr c.x c.y) c.y → s0.r = none → locateNext c s0 = s1 →
      QR c (s.pre c.y) (s.pre c.y) (fun w => Desc s.pre s.post c.y w) s.pre
        (removeEdge c s.tr c.x c.y) s1 := by
    intro s0 e0 hv0 hr0 hl
    have hvcs1 : ∀ w, w ∈ s1.vc → Desc s.pre s.post c.y w := fun w m => (hvc w).mp m
    have hvc0 : ∀ w, w ∈ s0.vc → Desc s.pre s.post c.y w := by
      intro w m
      have e1 := (locateNext_trig c s0).1
      rw [hl] at e1
      exact hvcs1 w (by rw [e1]; exact m)
    have hnp : NPT (fun w => Desc s.pre s.post c.y w) (removeEdge c s.tr c.x c.y) s1 := by
      intro w hw
      rw [← hl, (locateNext_pred_vc c s0).2.2 w (fun m => hw (hvc0 w m)), e0]
    refine ⟨hqe, hnp, ?_⟩
    rw [← hl]
    refine locateNext_rq c (s.pre c.y) _ s.pre s0 hvc0 ?_ hxlow ?_
    · exact cc_of_np c s.tr s.pre s.post O s0 (fun w _ => by rw [e0])
    · intro r hr; rw [hr0] at hr; exact absurd hr (by simp)
  exact key _ rfl rfl rfl h

end LNF.Reducible.DfsDel
