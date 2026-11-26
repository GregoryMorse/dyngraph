module

public import LNF.Reducible.DfsDeletionOld

public section

/-! The caller's set-up `delInit` (detach `y`, `vc := subTree(y)`, `ci := [pre y, inf]`, first
    trigger) establishes the starting invariants of the traversal. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- walking the detached tree from a descendant stack agrees with walking the old tree -/
theorem subT_agree (c : Cfg W) (T T1 : TreeS W) (a b : W → Nat) (O : OldD c T a b) (y x : W)
    (hag : ∀ v, v ≠ x → T1.succ v = T.succ v) (hxy : ¬ Desc a b y x) (hnr : ∀ v, v ∈ T.succ x → True) :
    ∀ (n : Nat) (st acc : List W), (∀ z ∈ st, Desc a b y z ∧ z ≠ c.root) →
      subT T1 n st acc = subT T n st acc := by
  intro n
  induction n with
  | zero => intro st acc _; rfl
  | succ n ih =>
    intro st acc hs
    cases st with
    | nil => rfl
    | cons v rest =>
      have hv := hs v List.mem_cons_self
      have hvx : v ≠ x := fun e => hxy (e ▸ hv.1)
      simp only [subT, hag v hvx]
      refine ih _ _ ?_
      intro z hz
      rcases List.mem_append.mp hz with m | m
      · have hm : z ∈ kidsOf c T v := by simpa [kidsOf, hv.2] using m
        have hk := O.kidIn v z hm
        exact ⟨⟨by have := hv.1.1; omega, by have := hv.1.2; omega⟩, kid_nonroot c T a b O v z hm⟩
      · exact hs z (List.mem_cons_of_mem _ m)

theorem locateNext_ci1 (c : Cfg W) (s : DS W) : (locateNext c s).ci1 = s.ci1 := by
  unfold locateNext
  split <;> rfl

theorem delInit_facts (c : Cfg W) (s s1 : DS W) (O : OldD c s.tr s.pre s.post)
    (hx : s.tr.pred c.y = some c.x) (hy : c.y ≠ c.root) (hb : sz s.pre s.post c.y ≤ c.wbud)
    (h : delInit c s = some s1) :
    B0 (s.pre c.y) s1 ∧ TInv c s1 ∧ (∀ w, w ∈ s1.vc ↔ Desc s.pre s.post c.y w) ∧
      s1.ci0 = s.pre c.y ∧ s1.ci1 = none ∧ s1.vis = [] ∧ s1.done = [] ∧ s1.lg = [] ∧
      s1.ts = s.pre c.y := by
  unfold delInit at h
  rw [if_pos hx] at h
  have hmem : c.y ∈ kidsOf c s.tr c.x := O.attached c.y c.x hx
  have hwf := removeEdge_wf c s.tr O.twf c.x c.y hmem
  have hsub := subTree_iff c s.tr s.pre s.post O c.y hy hb
  have hxy : ¬ Desc s.pre s.post c.y c.x := by
    have := O.kidIn c.x c.y hmem
    intro hd; have := hd.1; omega
  have hag : ∀ v, v ≠ c.x → (removeEdge c s.tr c.x c.y).succ v = s.tr.succ v := by
    intro v hv
    unfold removeEdge upd
    by_cases hr : c.x = c.root
    · simp [hr]
    · simp [hr, hv]
  have hsame : subTree c (removeEdge c s.tr c.x c.y) c.y = subTree c s.tr c.y := by
    unfold subTree
    exact subT_agree c s.tr _ s.pre s.post O c.y c.x hag hxy (fun _ _ => trivial) c.wbud [c.y] []
      (fun z hz => by
        have : z = c.y := List.mem_singleton.mp hz
        subst this
        exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, hy⟩)
  have key : ∀ s0 : DS W, s0.tr = removeEdge c s.tr c.x c.y → s0.vc = subTree c (removeEdge c s.tr c.x c.y) c.y →
      s0.vis = [] → s0.ci0 = s.pre c.y → s0.ci1 = none → s0.ts = s.pre c.y → s0.done = [] → s0.lg = [] →
      B0 (s.pre c.y) (locateNext c s0) ∧ TInv c (locateNext c s0) ∧
        (∀ w, w ∈ (locateNext c s0).vc ↔ Desc s.pre s.post c.y w) ∧ (locateNext c s0).ci0 = s.pre c.y ∧
        (locateNext c s0).ci1 = none ∧ (locateNext c s0).vis = [] ∧ (locateNext c s0).done = [] ∧
        (locateNext c s0).lg = [] ∧ (locateNext c s0).ts = s.pre c.y := by
    intro s0 e1 e2 e3 e4 e5 e6 e7 e8
    have hroot : c.root ∉ s0.vc := by
      intro m
      rw [e2, hsame] at m
      have : Desc s.pre s.post c.y c.root := (hsub c.root).mp m
      have h1 := (O.rootAll c.y).1
      have h2 := this.1
      have h3 : s.pre c.y = s.pre c.root := by omega
      exact hy (O.ainj _ _ h3)
    have hwf0 : TWF c s0.tr := e1 ▸ hwf
    have hB : B0 (s.pre c.y) s0 := ⟨fun w _ => by rw [e3]; simp, by rw [e4, e6]; exact Nat.le_refl _, by rw [e6, e8]; simp,
      fun v hv => by rw [e8] at hv; simp at hv, fun w hw => by rw [e7] at hw; simp at hw⟩
    have hl := locateNext_wf c s0 hwf0 hroot
    have hsm := locateNext_same c s0
    obtain ⟨hB1, _⟩ := same_br (s.pre c.y) hB hsm
    refine ⟨hB1, ⟨hl.1, by rw [hl.2]; exact hroot⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w; rw [hl.2, e2, hsame]; exact hsub w
    · rw [hsm.ci0, e4]
    · rw [locateNext_ci1, e5]
    · rw [hsm.vis, e3]
    · rw [hsm.done, e7]
    · rw [hsm.lg, e8]
    · rw [hsm.ts, e6]
  have := Option.some.inj h
  rw [← this]
  exact key _ rfl rfl rfl rfl rfl rfl rfl rfl

end LNF.Reducible.DfsDel
