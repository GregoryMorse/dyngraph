module

public import LNF.Reducible.DfsDeletionSemantics

public section

/-! Recursive-to-iterative refinement of the deletion traversal: the explicit frame stack of
    `delHybridDFS` (frames `u`, `iter`, `in_vc`, `pending_child`; `trigger`/`r` copied to the
    parent on return, i.e. threaded) as a task machine.  Every call `dvisit c n u s` is simulated
    by a run from `enter n u :: S` to `S`, for every continuation `S`.  The live cursor is the
    pair (budget, index); the child list is read from the current state at each step, and the
    pending-child test runs as its own task after the child frame is popped. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

inductive Task (W : Type u) where
  | enter (n : Nat) (u : W)
  /-- child cursor: depth fuel, frame vertex, graph flag, loop budget, list index -/
  | loop (n : Nat) (u : W) (g : Bool) (k : Nat) (i : Nat)
  /-- `pending_child` test after the child `v` returned, then continue at `i` -/
  | post (n : Nat) (u : W) (g : Bool) (k : Nat) (i : Nat) (v : W)
  | exit (u : W)

/-- one machine step -/
@[expose] def stepTask (c : Cfg W) : List (Task W) → DS W → List (Task W) × DS W
  | [], s => ([], s)
  | Task.enter 0 _ :: S, s => (S, s)
  | Task.enter (n + 1) u :: S, s =>
    let e := dEnter c u s
    (Task.loop n u e.1 c.bud 0 :: Task.exit u :: S, e.2)
  | Task.loop _ _ _ 0 _ :: S, s => (S, s)
  | Task.loop n u g (k + 1) i :: S, s =>
    match (frameKids c g u s)[i]? with
    | none => (S, s)
    | some v =>
      if childOK s g v = true then
        (Task.enter n v :: Task.post n u g k (i + 1) v :: S, childPre c g u v s)
      else (Task.loop n u g k (i + 1) :: S, s)
  | Task.post n u g k i v :: S, s => (Task.loop n u g k i :: S, dCheck c v s)
  | Task.exit u :: S, s => (S, dExit u s)

inductive MRun (c : Cfg W) : List (Task W) × DS W → List (Task W) × DS W → Prop where
  | refl (s : List (Task W) × DS W) : MRun c s s
  | step (s t r : List (Task W) × DS W) : stepTask c s.1 s.2 = t → MRun c t r → MRun c s r

theorem mrun_trans (c : Cfg W) {s t r : List (Task W) × DS W} (h1 : MRun c s t)
    (h2 : MRun c t r) : MRun c s r := by
  induction h1 with
  | refl => exact h2
  | step a b d e _ ih => exact MRun.step a b r e (ih h2)

theorem mrun_one (c : Cfg W) (s t : List (Task W) × DS W) (h : stepTask c s.1 s.2 = t) :
    MRun c s t := MRun.step s t t h (MRun.refl t)

/-- the cursor of a frame: running the remaining children from `loop n u g k i` -/
theorem loop_sim (c : Cfg W) (n : Nat)
    (ih : ∀ (S : List (Task W)) (v : W) (q : DS W),
      MRun c (Task.enter n v :: S, q) (S, dvisit c n v q))
    (u : W) (g : Bool) :
    ∀ (k i : Nat) (S : List (Task W)) (q : DS W),
      MRun c (Task.loop n u g k i :: S, q) (S, dloopF c (dvisit c n) u g k i q) := by
  intro k
  induction k with
  | zero =>
    intro i S q
    exact mrun_one c _ _ rfl
  | succ k ihk =>
    intro i S q
    cases hk : (frameKids c g u q)[i]? with
    | none =>
      have hs : dloopF c (dvisit c n) u g (k + 1) i q = q := by
        simp only [dloopF, hk]
      rw [hs]
      exact mrun_one c _ _ (by simp only [stepTask, hk])
    | some v =>
      by_cases hc : childOK q g v = true
      · have hs : dloopF c (dvisit c n) u g (k + 1) i q =
            dloopF c (dvisit c n) u g k (i + 1) (dCheck c v (dvisit c n v (childPre c g u v q))) := by
          simp only [dloopF, hk]
          rw [if_pos hc]
        rw [hs]
        refine MRun.step _ (Task.enter n v :: Task.post n u g k (i + 1) v :: S, childPre c g u v q) _
          ?_ ?_
        · simp only [stepTask, hk]
          rw [if_pos hc]
        · refine mrun_trans c (ih _ v _) ?_
          refine MRun.step _ (Task.loop n u g k (i + 1) :: S, dCheck c v (dvisit c n v (childPre c g u v q))) _
            rfl (ihk (i + 1) S _)
      · have hs : dloopF c (dvisit c n) u g (k + 1) i q = dloopF c (dvisit c n) u g k (i + 1) q := by
          simp only [dloopF, hk]
          rw [if_neg hc]
        rw [hs]
        refine MRun.step _ (Task.loop n u g k (i + 1) :: S, q) _ ?_ (ihk (i + 1) S q)
        simp only [stepTask, hk]
        rw [if_neg hc]

/-- every recursive call is simulated by the machine, for every continuation stack -/
theorem enter_sim (c : Cfg W) :
    ∀ (n : Nat) (S : List (Task W)) (u : W) (s : DS W),
      MRun c (Task.enter n u :: S, s) (S, dvisit c n u s) := by
  intro n
  induction n with
  | zero =>
    intro S u s
    exact mrun_one c _ _ rfl
  | succ n ih =>
    intro S u s
    refine MRun.step _ _ _ rfl ?_
    refine mrun_trans c (loop_sim c n (fun S' v q => ih S' v q) _ _ _ _ _ _) ?_
    exact MRun.step _ _ _ rfl (MRun.refl _)

/-- one pass of the driver: the explicit-stack program started on the root call -/
theorem stack_run (c : Cfg W) (N : Nat) (u : W) (s : DS W) :
    MRun c ([Task.enter N u], s) ([], dvisit c N u s) :=
  enter_sim c N [] u s

end LNF.Reducible.DfsDel
