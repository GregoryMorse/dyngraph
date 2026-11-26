module

public import LNF.Reducible.DfsInsertionContract
public import LNF.Reducible.DfsInsertionStack
public import LNF.Reducible.DfsDeletionContract
public import LNF.Reducible.DfsDeletionStack

public section

/-! Recursive-to-iterative transfer of both backend contracts.  Each explicit-stack machine is a
    deterministic step function that idles on the empty stack, so a run that empties the stack has
    exactly one possible final state; `stack_run` shows that state is the recursive result.  The
    iterative backends (`InsIter`: one machine run from the root call; `DelIter`: the driver's
    passes, each a machine run from the pass's root call) therefore produce exactly `dfsInsert` and
    `dfsDelete`, and inherit their D1-D3 contracts and their composition with the LNF clients. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u

namespace DfsIns

section Machine
variable {W : Type u} [DecidableEq W]

theorem mrun_halt_aux (c : Cfg W) : ∀ s t, MRun c s t → s.1 = [] → t = s := by
  intro s t h
  induction h with
  | refl => intro _; rfl
  | step s t r e _ ih =>
    intro hs
    obtain ⟨S, p⟩ := s
    simp only at hs
    subst hs
    have ht : t = ([], p) := by rw [← e]; rfl
    rw [ih (by rw [ht])]
    exact ht

theorem mrun_halt (c : Cfg W) (q : PState W) (t : List (Task W) × PState W)
    (h : MRun c ([], q) t) : t = ([], q) :=
  mrun_halt_aux c _ _ h rfl

theorem mrun_det (c : Cfg W) : ∀ s t, MRun c s t → ∀ q q', t = ([], q) → MRun c s ([], q') →
    q = q' := by
  intro s t h
  induction h with
  | refl s =>
    intro q q' ht h2
    subst ht
    exact (Prod.mk.inj (mrun_halt c q _ h2)).2.symm
  | step s t r e h ih =>
    intro q q' hr h2
    cases h2 with
    | refl =>
      have ht : t = ([], q') := by rw [← e]; rfl
      subst ht
      subst hr
      exact (Prod.mk.inj (mrun_halt c q' _ h)).2
    | step _ t' _ e' h2' =>
      have : t' = t := by rw [← e, ← e']
      subst this
      exact ih q q' hr h2'

/-- the explicit-stack program started on a call empties its stack exactly in the recursive
    result -/
theorem stack_run_iff (c : Cfg W) (N : Nat) (u : W) (p q : PState W) :
    MRun c ([Task.enter N u], p) ([], q) ↔ q = visit c N u p :=
  ⟨fun h => mrun_det c _ _ h q _ rfl (stack_run c N u p),
    fun h => by rw [h]; exact stack_run c N u p⟩

end Machine

section Backend
open Classical
variable {V : Type u}

/-- the iterative insertion backend's output: on a forward insertion, the state in which the
    explicit-stack program started on the root call empties its stack; nothing otherwise -/
@[expose] def InsIter (G : CollapseInputs V) (x y : V) (r : Option (PState (Option V))) : Prop :=
  if G.jungle.post (some x) < G.jungle.pre (some y) then
    ∃ f, r = some f ∧ MRun (insCfg G x y)
      ([Task.enter (cnt (insCfg G x y) (optInit G.jungle x y)) none], optInit G.jungle x y) ([], f)
  else r = none

theorem insIter_iff (G : CollapseInputs V) (x y : V) (r : Option (PState (Option V))) :
    InsIter G x y r ↔ r = dfsInsert G x y := by
  unfold InsIter dfsInsert
  by_cases fwd : G.jungle.post (some x) < G.jungle.pre (some y)
  · rw [ite_eq_left fwd, ite_eq_left fwd]
    constructor
    · rintro ⟨f, rfl, h⟩
      rw [(stack_run_iff _ _ _ _ _).mp h]
    · intro h
      exact ⟨_, h, stack_run _ _ _ _⟩
  · rw [ite_eq_right fwd, ite_eq_right fwd]

theorem insIter_some (G : CollapseInputs V) (x y : V) : InsIter G x y (dfsInsert G x y) :=
  (insIter_iff G x y _).mpr rfl

end Backend

section Contract
variable {V : Type u} [DecidableEq V]

/-- D1-D3 for the iterative insertion backend -/
theorem insIter_contract (G : CollapseInputs V) (valid : ValidInput G) (reg : ∀ v, v ∈ G.vertices)
    (dense : DfsDel.JDense G.jungle) (x y : V) (fresh : G.edge x y = false)
    (r : Option (PState (Option V))) (hr : InsIter G x y r) :
    ∃ (cur : CollapseInputs V) (moved : Option (List V)),
      InsertionReportContract G cur x y moved ∧ ValidInput cur ∧ DfsDel.JDense cur.jungle ∧
      (moved = none ↔ r = none) ∧
      ∀ f, r = some f → moved = some (insMoved G y f) ∧
        cur.jungle.pre = f.s.pre ∧ cur.jungle.post = f.s.post ∧
        (∀ v, f.par (some v) = some (cur.jungle.parent v)) := by
  rw [insIter_iff] at hr
  subst hr
  exact dfsInsert_contract G valid reg dense x y fresh

end Contract

end DfsIns

namespace DfsDel

section Machine
variable {W : Type u} [DecidableEq W]

theorem mrun_halt_aux (c : Cfg W) : ∀ s t, MRun c s t → s.1 = [] → t = s := by
  intro s t h
  induction h with
  | refl => intro _; rfl
  | step s t r e _ ih =>
    intro hs
    obtain ⟨S, p⟩ := s
    simp only at hs
    subst hs
    have ht : t = ([], p) := by rw [← e]; rfl
    rw [ih (by rw [ht])]
    exact ht

theorem mrun_halt (c : Cfg W) (q : DS W) (t : List (Task W) × DS W)
    (h : MRun c ([], q) t) : t = ([], q) :=
  mrun_halt_aux c _ _ h rfl

theorem mrun_det (c : Cfg W) : ∀ s t, MRun c s t → ∀ q q', t = ([], q) → MRun c s ([], q') →
    q = q' := by
  intro s t h
  induction h with
  | refl s =>
    intro q q' ht h2
    subst ht
    exact (Prod.mk.inj (mrun_halt c q _ h2)).2.symm
  | step s t r e h ih =>
    intro q q' hr h2
    cases h2 with
    | refl =>
      have ht : t = ([], q') := by rw [← e]; rfl
      subst ht
      subst hr
      exact (Prod.mk.inj (mrun_halt c q' _ h)).2
    | step _ t' _ e' h2' =>
      have : t' = t := by rw [← e, ← e']
      subst this
      exact ih q q' hr h2'

theorem stack_run_iff (c : Cfg W) (N : Nat) (u : W) (s q : DS W) :
    MRun c ([Task.enter N u], s) ([], q) ↔ q = dvisit c N u s :=
  ⟨fun h => mrun_det c _ _ h q _ rfl (stack_run c N u s),
    fun h => by rw [h]; exact stack_run c N u s⟩

/-- the iterative deletion driver: while vertices remain to be re-hung, one pass of the
    explicit-stack program from the pass's root call, within the pass budget -/
inductive DelIter (c : Cfg W) (N : Nat) : Nat → DS W → DS W → Prop where
  | zero (s : DS W) : DelIter c N 0 s s
  | done (k : Nat) (s : DS W) : s.vc = [] → DelIter c N (k + 1) s s
  | pass (k : Nat) (s s' t : DS W) : s.vc ≠ [] →
      MRun c ([Task.enter N (s.r.getD c.root)], s) ([], s') → DelIter c N k s' t →
      DelIter c N (k + 1) s t

theorem delIter_iff (c : Cfg W) (N : Nat) :
    ∀ k s t, DelIter c N k s t ↔ t = delRun c N k s := by
  intro k
  induction k with
  | zero =>
    intro s t
    constructor
    · intro h
      cases h
      rfl
    · intro h
      rw [h]
      exact DelIter.zero s
  | succ k ih =>
    intro s t
    constructor
    · intro h
      cases h with
      | done _ s hvc =>
        show s = (if s.vc = [] then s else delRun c N k (dvisit c N (s.r.getD c.root) s))
        rw [ite_eq_left hvc]
      | pass _ s s' t hvc hrun hrest =>
        show t = (if s.vc = [] then s else delRun c N k (dvisit c N (s.r.getD c.root) s))
        rw [ite_eq_right hvc, ← (stack_run_iff c N _ s s').mp hrun]
        exact (ih s' t).mp hrest
    · intro h
      have h' : t = (if s.vc = [] then s else delRun c N k (dvisit c N (s.r.getD c.root) s)) := h
      by_cases hvc : s.vc = []
      · rw [ite_eq_left hvc] at h'
        subst h'
        exact DelIter.done k t hvc
      · rw [ite_eq_right hvc] at h'
        exact DelIter.pass k s _ t hvc (stack_run c N _ s) ((ih _ t).mpr h')

end Machine

section Contract
variable {V : Type u} [DecidableEq V]

/-- the iterative deletion backend's output: on a tree deletion, the state in which the iterative
    driver stops after the initial `subtree(y)` collection; nothing otherwise -/
@[expose] def DelIterOut (G : CollapseInputs V) (x y : V) (r : Option (DS (Option V))) : Prop :=
  match delInit (delCfg G x y) (delState G) with
  | none => r = none
  | some s0 => ∃ f, r = some f ∧ DelIter (delCfg G x y) (delSpan G + 1) (G.jungle.pre (some y)) s0 f

theorem delIterOut_iff (G : CollapseInputs V) (x y : V) (r : Option (DS (Option V))) :
    DelIterOut G x y r ↔ r = dfsDelete G x y := by
  unfold DelIterOut dfsDelete
  cases delInit (delCfg G x y) (delState G) with
  | none => exact Iff.rfl
  | some s0 =>
    constructor
    · rintro ⟨f, rfl, h⟩
      rw [(delIter_iff _ _ _ _ _).mp h]
      rfl
    · intro h
      exact ⟨_, h, (delIter_iff _ _ _ _ _).mpr rfl⟩

theorem delIterOut_some (G : CollapseInputs V) (x y : V) : DelIterOut G x y (dfsDelete G x y) :=
  (delIterOut_iff G x y _).mpr rfl

/-- D1-D3 for the iterative deletion backend -/
theorem delIter_contract (G : CollapseInputs V) (valid : ValidInput G) (reg : ∀ v, v ∈ G.vertices)
    (dense : JDense G.jungle) (x y : V) (r : Option (DS (Option V))) (hr : DelIterOut G x y r) :
    ∃ (cur : CollapseInputs V) (moved : Option (List V)),
      DeletionReportContract G cur x y moved ∧ ValidInput cur ∧ JDense cur.jungle ∧
      (moved = none ↔ r = none) ∧
      ∀ f, r = some f → moved = some (delMoved G x y) ∧
        cur.jungle.pre = f.pre ∧ cur.jungle.post = f.post ∧
        (∀ v, f.tr.pred (some v) = some (cur.jungle.parent v)) ∧
        (∀ t, f.rev (f.pre t) = t ∧ f.rev (f.post t) = t) := by
  rw [delIterOut_iff] at hr
  subst hr
  exact dfsDelete_contract G valid reg dense x y

end Contract

end DfsDel

end LNF.Reducible
