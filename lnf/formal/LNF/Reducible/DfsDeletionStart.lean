module

public import LNF.Reducible.DfsDeletionSL
public import LNF.Reducible.DfsDeletionInit
import LNF.Reducible.DfsDeletionPredStable

public section

/-! The starting state of a deletion satisfies the parent/kid-stability bundle `QE` with
    `V0 = Desc y` (the deleted subtree) and `T0 = removeEdge x y` of the old tree. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem delInit_qe (c : Cfg W) (s s1 : DS W) (O : OldD c s.tr s.pre s.post)
    (hx : s.tr.pred c.y = some c.x) (hy : c.y ≠ c.root) (hb : sz s.pre s.post c.y ≤ c.wbud)
    (h : delInit c s = some s1) :
    QE c (s.pre c.y) (fun w => Desc s.pre s.post c.y w) (removeEdge c s.tr c.x c.y) s1 := by
  obtain ⟨hB, hT, hvc, _⟩ := delInit_facts c s s1 O hx hy hb h
  unfold delInit at h
  rw [if_pos hx] at h
  injection h with h
  have key : ∀ s0 : DS W, s0.tr = removeEdge c s.tr c.x c.y → locateNext c s0 = s1 →
      QE c (s.pre c.y) (fun w => Desc s.pre s.post c.y w) (removeEdge c s.tr c.x c.y) s1 := by
    intro s0 e0 hl
    have e1 := (locateNext_trig c s0).1
    rw [hl] at e1
    refine ⟨⟨hT, hB, ?_, fun w m => (hvc w).mp m⟩, ?_⟩
    · intro p hp v hv
      rw [← hl] at hv
      rcases locateNext_kids c s0 p v hv with h1 | h1
      · rw [e0, kidsOf_removeEdge] at h1
        have h2 : v ∈ kidsOf c s.tr p := by
          by_cases hpx : p = c.x
          · rw [if_pos hpx] at h1; exact List.mem_of_mem_erase h1
          · rw [if_neg hpx] at h1; exact h1
        have hk := O.kidIn p v h2
        exact ⟨by have := hp.1; omega, by have := hp.2; omega⟩
      · have : v ∈ s1.vc := by rw [e1]; exact h1
        exact (hvc v).mp this
    · rw [← hl]
      refine locateNext_eq c _ _ _ ?_ ?_
      · intro p _; rw [e0]
      · intro w hw
        have : w ∈ s1.vc := by rw [e1]; exact hw
        exact (hvc w).mp this
  exact key _ rfl h

end LNF.Reducible.DfsDel
