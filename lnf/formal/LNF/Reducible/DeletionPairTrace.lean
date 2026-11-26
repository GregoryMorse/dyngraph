module

public import LNF.AllAnyTrace
public import LNF.CostSums
public import LNF.Reducible.DeletionPhysicalRelease

public section

/-! Pair traces at the actual deletion-ascent shortcut positions. Every
legal inner pop order is retained. The traced all/any result is exactly
the existing shortcut, and a trace is derived from every actual ascent
run, rather than supplied as a desired complexity certificate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def deletionShortcutTrace (J : Jungle V) (state : DeletionSweepState V) : List (V × V) × Bool :=
  allAnyTrace (fun key seed => decide
    (J.pre (some key) ≤ J.pre (some seed) ∧ J.post (some seed) ≤ J.post (some key)))
    state.remaining state.queue

theorem deletionShortcutTrace_result (J : Jungle V) (state : DeletionSweepState V) :
    (deletionShortcutTrace J state).2 = deletionAscentShortcut J state :=
  allAnyTrace_result _ _ _

theorem deletionShortcutTrace_pair_count_le (J : Jungle V) (state : DeletionSweepState V) :
    (deletionShortcutTrace J state).1.length ≤ state.remaining.length * state.queue.length :=
  allAnyTrace_pair_count_le _ _ _

variable [DecidableEq V]

/-- The SAME source ascent branches, retaining initial states at all tested
levels and exact short-circuit predicate-call pairs at each such state. -/
inductive DeletionAscentPairRun (I : CollapseInputs V) (query : V → V) (head : V) :
    V → DeletionSweepState V → DeletionAscentResult V → Nat → Nat →
      List (DeletionSweepState V) → List (V × V) → Prop where
  | shortcut (level : V) (state : DeletionSweepState V) (stop : DeletionSweepShortcut I.jungle state) :
      DeletionAscentPairRun I query head level state ⟨some level, state⟩ 1 0 [state]
        (deletionShortcutTrace I.jungle state).1
  | finish_none {level : V} {initial swept : DeletionSweepState V} {n : Nat}
      (notStop : ¬ DeletionSweepShortcut I.jungle initial)
      (sweep : DeletionSweepRun I query head level initial swept n) (empty : swept.queue = [])
      (next : swept.headers level = none) :
      DeletionAscentPairRun I query head level initial ⟨none, swept⟩ 1 n [initial]
        (deletionShortcutTrace I.jungle initial).1
  | finish_empty {level parent : V} {initial swept : DeletionSweepState V} {n : Nat}
      (notStop : ¬ DeletionSweepShortcut I.jungle initial)
      (sweep : DeletionSweepRun I query head level initial swept n) (empty : swept.queue = [])
      (next : swept.headers level = some parent) (pendingEmpty : swept.remaining = []) :
      DeletionAscentPairRun I query head level initial ⟨some parent, swept⟩ 1 n [initial]
        (deletionShortcutTrace I.jungle initial).1
  | ascend {level parent : V} {initial swept : DeletionSweepState V} {n iterations pops : Nat}
      {result : DeletionAscentResult V} {visits : List (DeletionSweepState V)} {tests : List (V × V)}
      (notStop : ¬ DeletionSweepShortcut I.jungle initial)
      (sweep : DeletionSweepRun I query head level initial swept n) (empty : swept.queue = [])
      (next : swept.headers level = some parent) (pendingNonempty : swept.remaining ≠ [])
      (tail : DeletionAscentPairRun I query head parent (deletionAscentReseed I query head parent swept)
        result iterations pops visits tests) :
      DeletionAscentPairRun I query head level initial result (1 + iterations) (n + pops)
        (initial :: visits) ((deletionShortcutTrace I.jungle initial).1 ++ tests)

theorem deletionAscentPairRun_forget {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    {visits : List (DeletionSweepState V)} {tests : List (V × V)}
    (run : DeletionAscentPairRun I query head level initial result iterations pops visits tests) :
    DeletionAscentRun I query head level initial result iterations pops := by
  induction run with
  | shortcut level state stop => exact DeletionAscentRun.shortcut level state stop
  | finish_none notStop sweep empty next => exact DeletionAscentRun.finish_none notStop sweep empty next
  | finish_empty notStop sweep empty next pendingEmpty =>
      exact DeletionAscentRun.finish_empty notStop sweep empty next pendingEmpty
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      exact DeletionAscentRun.ascend notStop sweep empty next pendingNonempty ih

/-- The trace is a conclusion for EVERY source ascent run and legal pop order. -/
theorem deletionAscentRun_has_pair_trace {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    ∃ visits tests, DeletionAscentPairRun I query head level initial result iterations pops visits tests := by
  induction run with
  | shortcut level state stop => exact ⟨_, _, DeletionAscentPairRun.shortcut level state stop⟩
  | finish_none notStop sweep empty next => exact ⟨_, _, DeletionAscentPairRun.finish_none notStop sweep empty next⟩
  | finish_empty notStop sweep empty next pendingEmpty =>
      exact ⟨_, _, DeletionAscentPairRun.finish_empty notStop sweep empty next pendingEmpty⟩
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      obtain ⟨visits, tests, traced⟩ := ih
      exact ⟨_, _, DeletionAscentPairRun.ascend notStop sweep empty next pendingNonempty traced⟩

theorem deletionAscentPairRun_visit_count {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    {visits : List (DeletionSweepState V)} {tests : List (V × V)}
    (run : DeletionAscentPairRun I query head level initial result iterations pops visits tests) :
    visits.length = iterations := by
  induction run with
  | shortcut => rfl
  | finish_none => rfl
  | finish_empty => rfl
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      simp only [List.length_cons, ih, Nat.add_comm]

/-- The manuscript's itemized sum, counting actual all/any short-circuit calls. -/
theorem deletionAscentPairRun_tests_le_itemized {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    {visits : List (DeletionSweepState V)} {tests : List (V × V)}
    (run : DeletionAscentPairRun I query head level initial result iterations pops visits tests) :
    tests.length ≤ vertexWeightSum (fun state => state.remaining.length * state.queue.length) visits := by
  induction run with
  | shortcut level state stop =>
      simpa only [vertexWeightSum_cons, vertexWeightSum_nil, Nat.add_zero] using deletionShortcutTrace_pair_count_le I.jungle state
  | @finish_none level initial swept n notStop sweep empty next =>
      simpa only [vertexWeightSum_cons, vertexWeightSum_nil, Nat.add_zero] using deletionShortcutTrace_pair_count_le I.jungle initial
  | @finish_empty level parent initial swept n notStop sweep empty next pendingEmpty =>
      simpa only [vertexWeightSum_cons, vertexWeightSum_nil, Nat.add_zero] using deletionShortcutTrace_pair_count_le I.jungle initial
  | @ascend level parent initial swept n iterations pops result visits tests notStop sweep empty next pendingNonempty tail ih =>
      rw [List.length_append, vertexWeightSum_cons]
      exact Nat.add_le_add (deletionShortcutTrace_pair_count_le I.jungle initial) ih

end LNF.Reducible
