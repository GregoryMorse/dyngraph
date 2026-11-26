module

public import LNF.Reducible.DfsInsertionSemantics

public section

/-! Recursive-to-iterative refinement of the insertion DFS: an explicit-stack machine whose
    frames are the recursive continuations (entry of a vertex, the remaining child cursor of a
    running frame, and the pending exit).  Every recursive call `visit c n u p` is simulated by a
    run of the machine from `enter n u :: S` to `S` with the same final state, for every
    continuation stack `S`.  The machine step is a function, so the simulation is a deterministic
    execution; it carries the same fuel as the recursion, the same child snapshot (`kids` is
    fixed when the frame is entered) and the same window update on graph-frame pulls. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

inductive Task (W : Type u) where
  | enter (n : Nat) (u : W)
  | loop (n : Nat) (u : W) (g : Bool) (kids : List W)
  | exit (u : W)

/-- the state after a graph frame `u` pulls `v` (same as the recursion's inline update) -/
@[expose] def pullS (p : PState W) (u v : W) : PState W :=
  ⟨{ p.s with chi := max p.s.chi (p.s.post v), gs := v :: p.s.gs }, setPar p.par v u⟩

/-- one machine step -/
@[expose] def stepTask (c : Cfg W) : List (Task W) → PState W → List (Task W) × PState W
  | [], p => ([], p)
  | Task.enter 0 _ :: S, p => (S, p)
  | Task.enter (n + 1) u :: S, p =>
    let p1 : PState W := { p with s := enterStep c.t u p.s }
    let g := decide (u ∈ p1.s.gs)
    let p2 : PState W := if g then { p1 with par := clearKids c.root p1.par u } else p1
    let kids := if g then c.gsucc u else kidsOf c.vs p2.s.pre p2.par u
    (Task.loop n u g kids :: Task.exit u :: S, p2)
  | Task.loop _ _ _ [] :: S, p => (S, p)
  | Task.loop n u g (v :: vs) :: S, p =>
    if g then
      if overlap c p.s v && !subsetCi c p.s v && decide (v ∉ p.s.vis) then
        (Task.enter n v :: Task.loop n u g vs :: S, pullS p u v)
      else (Task.loop n u g vs :: S, p)
    else
      if overlap c p.s v && decide (v ∉ p.s.vis) then
        (Task.enter n v :: Task.loop n u g vs :: S, p)
      else (Task.loop n u g vs :: S, p)
  | Task.exit u :: S, p => (S, { p with s := exitStep u p.s })

/-- reachability of machine configurations -/
inductive MRun (c : Cfg W) : List (Task W) × PState W → List (Task W) × PState W → Prop where
  | refl (s : List (Task W) × PState W) : MRun c s s
  | step (s t r : List (Task W) × PState W) : stepTask c s.1 s.2 = t → MRun c t r → MRun c s r

theorem mrun_trans (c : Cfg W) {s t r : List (Task W) × PState W} (h1 : MRun c s t)
    (h2 : MRun c t r) : MRun c s r := by
  induction h1 with
  | refl => exact h2
  | step a b d e _ ih => exact MRun.step a b r e (ih h2)

theorem mrun_one (c : Cfg W) (s t : List (Task W) × PState W) (h : stepTask c s.1 s.2 = t) :
    MRun c s t := MRun.step s t t h (MRun.refl t)

/-- the child cursor of a frame: running the remaining kids from the loop frame -/
theorem loop_sim (c : Cfg W) (n : Nat)
    (ih : ∀ (S : List (Task W)) (v : W) (q : PState W),
      MRun c (Task.enter n v :: S, q) (S, visit c n v q))
    (u : W) (g : Bool) (kids : List W) :
    ∀ (S : List (Task W)) (q : PState W),
      MRun c (Task.loop n u g kids :: S, q)
        (S, kids.foldl (fun q' v => childStep c (visit c n) g u v q') q) := by
  induction kids with
  | nil =>
    intro S q
    exact mrun_one c _ _ rfl
  | cons v vs ihk =>
    intro S q
    simp only [List.foldl_cons]
    cases g with
    | false =>
      by_cases hc : (overlap c q.s v && decide (v ∉ q.s.vis)) = true
      · have hs : childStep c (visit c n) false u v q = visit c n v q := by
          unfold childStep
          simp only [Bool.false_eq_true, ite_false]
          rw [if_pos hc]
        rw [hs]
        refine MRun.step _ (Task.enter n v :: Task.loop n u false vs :: S, q) _ ?_ ?_
        · simp only [stepTask, Bool.false_eq_true, ite_false]
          rw [if_pos hc]
        · exact mrun_trans c (ih _ v q) (ihk S _)
      · have hs : childStep c (visit c n) false u v q = q := by
          unfold childStep
          simp only [Bool.false_eq_true, ite_false]
          rw [if_neg hc]
        rw [hs]
        refine MRun.step _ (Task.loop n u false vs :: S, q) _ ?_ (ihk S q)
        simp only [stepTask, Bool.false_eq_true, ite_false]
        rw [if_neg hc]
    | true =>
      by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
      · have hs : childStep c (visit c n) true u v q = visit c n v (pullS q u v) := by
          unfold childStep
          simp only [ite_true]
          rw [if_pos hc]
          rfl
        rw [hs]
        refine MRun.step _ (Task.enter n v :: Task.loop n u true vs :: S, pullS q u v) _ ?_ ?_
        · simp only [stepTask, ite_true]
          rw [if_pos hc]
        · exact mrun_trans c (ih _ v _) (ihk S _)
      · have hs : childStep c (visit c n) true u v q = q := by
          unfold childStep
          simp only [ite_true]
          rw [if_neg hc]
        rw [hs]
        refine MRun.step _ (Task.loop n u true vs :: S, q) _ ?_ (ihk S q)
        simp only [stepTask, ite_true]
        rw [if_neg hc]

/-- every recursive call is simulated by the machine, for every continuation stack -/
theorem enter_sim (c : Cfg W) :
    ∀ (n : Nat) (S : List (Task W)) (u : W) (p : PState W),
      MRun c (Task.enter n u :: S, p) (S, visit c n u p) := by
  intro n
  induction n with
  | zero =>
    intro S u p
    exact mrun_one c _ _ rfl
  | succ n ih =>
    intro S u p
    refine MRun.step _ _ _ rfl ?_
    refine mrun_trans c (loop_sim c n (fun S' v q => ih S' v q) _ _ _ _ _) ?_
    exact MRun.step _ _ _ rfl (MRun.refl _)

/-- the explicit-stack program started on the root call terminates with the recursive result -/
theorem stack_run (c : Cfg W) (N : Nat) (u : W) (p : PState W) :
    MRun c ([Task.enter N u], p) ([], visit c N u p) :=
  enter_sim c N [] u p

end LNF.Reducible.DfsIns
