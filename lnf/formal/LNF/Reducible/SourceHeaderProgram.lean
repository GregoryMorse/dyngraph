module

public import LNF.Reducible.SourceSeedProgram

public section

/-! Literal dictionary/scalar/helper events for the frozen source header
query. The old-header/overlay guard is kept even when an overlay value is
NONE. Ancestor calls expand the shipped interval helper's short circuit.
These are API operation counts; dictionary probes, Python integer runtime
and actual representation of the DFS tables remain explicit obligations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

inductive SourceHeaderHelper where
  | eff | ancestor | rangeSubset | findHeader | backEdge

inductive SourceHeaderEvent (V : Type u) where
  | dictionary : SourceDictionaryEvent V → SourceHeaderEvent V
  | intervalRead : Option V → SourceHeaderEvent V
  | intervalIndex : Option V → Bool → SourceHeaderEvent V
  | parentRead : V → SourceHeaderEvent V
  | zeroTest : V → SourceHeaderEvent V
  | comparison : SourceHeaderEvent V
  | negate : SourceHeaderEvent V
  | assign : V → SourceHeaderEvent V
  | call : SourceHeaderHelper → SourceHeaderEvent V
  | returnValue : SourceHeaderHelper → SourceHeaderEvent V

/-- `dfs_int[y]`, `dfs_int[x]`, then the literal range-subset helper.
The second pair of tuple reads and comparison is skipped when the first
comparison fails. NONE uses the actual virtual-root interval. -/
@[expose] def sourceAncestorProgram (J : Jungle V) (ancestor : Option V) (node : V) :
    Bool × List (SourceHeaderEvent V) :=
  let first := [.call .ancestor, .intervalRead (some node), .intervalRead ancestor,
    .call .rangeSubset, .intervalIndex (some node) false, .intervalIndex ancestor false, .comparison]
  if J.pre ancestor ≤ J.pre (some node) then
    (decide (J.post (some node) ≤ J.post ancestor), first ++
      [.intervalIndex (some node) true, .intervalIndex ancestor true, .comparison,
        .returnValue .rangeSubset, .returnValue .ancestor])
  else (false, first ++ [.returnValue .rangeSubset, .returnValue .ancestor])

theorem sourceAncestorProgram_value (J : Jungle V) (ancestor : Option V) (node : V) :
    (sourceAncestorProgram J ancestor node).1 = true ↔ rootAwareAncestor J ancestor node := by
  rw [rootAwareAncestor_interval]
  by_cases first : J.pre ancestor ≤ J.pre (some node) <;>
    simp [sourceAncestorProgram, first]

theorem sourceAncestorProgram_operations (J : Jungle V) (ancestor : Option V) (node : V) :
    (sourceAncestorProgram J ancestor node).2.length ≤ 12 := by
  by_cases first : J.pre ancestor ≤ J.pre (some node) <;>
    simp [sourceAncestorProgram, first]

@[expose] def sourceEffTrace (headers : V → Option V) (overlay : Overlay V) (node : V) :
    List (SourceHeaderEvent V) :=
  [.call .eff] ++ (sourceEffProgram headers overlay node).2.map SourceHeaderEvent.dictionary ++
    [.returnValue .eff]

theorem sourceEffTrace_operations (headers : V → Option V) (overlay : Overlay V) (node : V) :
    (sourceEffTrace headers overlay node).length = 4 := by
  simp only [sourceEffTrace, List.length_append, List.length_map,
    sourceEffProgram_operations, List.length_cons, List.length_nil]

/-- The left disjunction reads overlay membership only when the OLD
committed header is zero, preserving Python's `or` short circuit. -/
@[expose] def sourceHeaderLeft (headers : V → Option V) (overlay : Overlay V) (source : V) :
    Bool × List (SourceHeaderEvent V) :=
  match headers source with
  | some _ => (true, [.dictionary (.readBase source), .zeroTest source])
  | none => (decide (overlay.heads source ≠ none),
      [.dictionary (.readBase source), .zeroTest source, .dictionary (.containsOverlay source)])

theorem sourceHeaderLeft_value (headers : V → Option V) (overlay : Overlay V) (source : V) :
    (sourceHeaderLeft headers overlay source).1 = true ↔
      headers source ≠ none ∨ overlay.heads source ≠ none := by
  cases old : headers source <;> simp [sourceHeaderLeft, old]

theorem sourceHeaderLeft_operations (headers : V → Option V) (overlay : Overlay V) (source : V) :
    (sourceHeaderLeft headers overlay source).2.length ≤ 3 := by
  cases old : headers source <;> simp [sourceHeaderLeft, old]

@[expose] def sourceHeaderGuard (J : Jungle V) (headers : V → Option V) (overlay : Overlay V)
    (source head : V) : Bool × List (SourceHeaderEvent V) :=
  let left := sourceHeaderLeft headers overlay source
  if left.1 then
    let effective := sourceEffProgram headers overlay source
    let ancestor := sourceAncestorProgram J effective.1 head
    (!ancestor.1, left.2 ++ sourceEffTrace headers overlay source ++ ancestor.2 ++ [.negate])
  else (false, left.2)

theorem sourceHeaderGuard_value (J : Jungle V) (headers : V → Option V) (overlay : Overlay V)
    (source head : V) :
    (sourceHeaderGuard J headers overlay source head).1 = true ↔
      optionClimbGuard J headers overlay.heads source head := by
  have ancestor := sourceAncestorProgram_value J (sourceEffProgram headers overlay source).1 head
  rw [sourceEffProgram_value] at ancestor
  have optionGuard : optionClimbGuard J headers overlay.heads source head ↔
      (headers source ≠ none ∨ overlay.heads source ≠ none) ∧
        ¬ rootAwareAncestor J (effectiveHeaders headers overlay.heads source) head := by
    cases overridden : overlay.heads source with
    | none => cases committed : headers source <;>
        simp [optionClimbGuard, effectiveHeaders, overridden, committed, rootAwareAncestor]
    | some value => cases value <;>
        simp [optionClimbGuard, effectiveHeaders, overridden, rootAwareAncestor]
  rw [optionGuard]
  by_cases left : (sourceHeaderLeft headers overlay source).1 = true
  · have available := (sourceHeaderLeft_value headers overlay source).mp left
    simp only [sourceHeaderGuard, ite_eq_left left, sourceEffProgram_value]
    rw [Bool.not_eq]
    change (¬ (sourceAncestorProgram J (effectiveHeaders headers overlay.heads source) head).1 = true) ↔ _
    rw [ancestor]
    exact ⟨fun outside => ⟨available, outside⟩, fun pair => pair.2⟩
  · have unavailable : ¬ (headers source ≠ none ∨ overlay.heads source ≠ none) :=
      fun present => left ((sourceHeaderLeft_value headers overlay source).mpr present)
    simp [sourceHeaderGuard, left, unavailable]

theorem sourceHeaderGuard_stopped (J : Jungle V) (headers : V → Option V) (overlay : Overlay V)
    (source head : V) :
    (sourceHeaderGuard J headers overlay source head).1 = false ↔
      ClimbStopped J (effectiveHeaders headers overlay.heads) head source := by
  rw [Bool.eq_false_iff]
  change (¬ (sourceHeaderGuard J headers overlay source head).1 = true) ↔ _
  rw [sourceHeaderGuard_value]
  cases current : effectiveHeaders headers overlay.heads source with
  | none => simp [optionClimbGuard, ClimbStopped, current]
  | some parent => simp [optionClimbGuard, ClimbStopped, current]

theorem sourceHeaderGuard_operations (J : Jungle V) (headers : V → Option V) (overlay : Overlay V)
    (source head : V) : (sourceHeaderGuard J headers overlay source head).2.length ≤ 20 := by
  have left := sourceHeaderLeft_operations headers overlay source
  have effective := sourceEffTrace_operations headers overlay source
  have ancestor := sourceAncestorProgram_operations J (sourceEffProgram headers overlay source).1 head
  by_cases enabled : (sourceHeaderLeft headers overlay source).1 = true
  · simp only [sourceHeaderGuard, ite_eq_left enabled, List.length_append,
      List.length_cons, List.length_nil]
    omega
  · simpa only [sourceHeaderGuard, ite_eq_right enabled] using Nat.le_trans left (by omega)

/-- Each body re-evaluates `eff(xs)` rather than reusing the guard's read. -/
inductive SourceHeaderRun (J : Jungle V) (headers : V → Option V) (overlay : Overlay V) (head : V) :
    V → V → List (SourceHeaderEvent V) → Nat → Prop where
  | stop {source : V} : (sourceHeaderGuard J headers overlay source head).1 = false →
      SourceHeaderRun J headers overlay head source source
        ((sourceHeaderGuard J headers overlay source head).2 ++ [.returnValue .findHeader]) 0
  | step {source parent result : V} {events : List (SourceHeaderEvent V)} {steps : Nat} :
      (sourceHeaderGuard J headers overlay source head).1 = true →
      (sourceEffProgram headers overlay source).1 = some parent →
      SourceHeaderRun J headers overlay head parent result events steps →
      SourceHeaderRun J headers overlay head source result
        ((sourceHeaderGuard J headers overlay source head).2 ++ sourceEffTrace headers overlay source ++
          [.assign parent] ++ events) (steps + 1)

theorem sourceHeaderRun_climb (J : Jungle V) (headers : V → Option V) (overlay : Overlay V) (head : V)
    {source result : V} {events : List (SourceHeaderEvent V)} {steps : Nat}
    (run : SourceHeaderRun J headers overlay head source result events steps) :
    ClimbRun J (effectiveHeaders headers overlay.heads) head source result steps := by
  induction run with
  | stop guard => exact ClimbRun.stop ((sourceHeaderGuard_stopped J headers overlay _ head).mp guard)
  | @step source parent result events steps guard effective tail ih =>
    have link : effectiveHeaders headers overlay.heads source = some parent :=
      (sourceEffProgram_value headers overlay source).symm.trans effective
    obtain ⟨other, atOther, outside⟩ := (sourceHeaderGuard_value J headers overlay source head).mp guard
    have same := Option.some.inj (atOther.symm.trans link)
    subst other
    exact ClimbRun.step link outside ih

theorem sourceHeaderRun_operations (J : Jungle V) (headers : V → Option V) (overlay : Overlay V) (head : V)
    {source result : V} {events : List (SourceHeaderEvent V)} {steps : Nat}
    (run : SourceHeaderRun J headers overlay head source result events steps) :
    events.length ≤ 25 * steps + 21 := by
  induction run with
  | @stop source guard =>
    have size := sourceHeaderGuard_operations J headers overlay source head
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.mul_zero]
    omega
  | @step source parent result events steps guard effective tail ih =>
    have size := sourceHeaderGuard_operations J headers overlay source head
    simp only [List.length_append, sourceEffTrace_operations, List.length_cons, List.length_nil]
    omega

/-- This executable recursion uses the same effective-header rank as the
existing helper; the generated literal guard is proved to choose precisely
these branches by `sourceHeaderWhile_run`. -/
@[expose] def sourceHeaderWhile (J : Jungle V) (headers : V → Option V) (overlay : Overlay V)
    (strict : StrictHeaders J (effectiveHeaders headers overlay.heads)) (source head : V) :
    V × List (SourceHeaderEvent V) :=
  match current : effectiveHeaders headers overlay.heads source with
  | none => (source, (sourceHeaderGuard J headers overlay source head).2 ++ [.returnValue .findHeader])
  | some parent => if intervalAncestor J parent head then
      (source, (sourceHeaderGuard J headers overlay source head).2 ++ [.returnValue .findHeader])
    else
      let rest := sourceHeaderWhile J headers overlay strict parent head
      (rest.1, (sourceHeaderGuard J headers overlay source head).2 ++ sourceEffTrace headers overlay source ++
        [.assign parent] ++ rest.2)
termination_by J.pre (some source)
decreasing_by exact strict source parent current

theorem sourceHeaderWhile_run (J : Jungle V) (headers : V → Option V) (overlay : Overlay V)
    (strict : StrictHeaders J (effectiveHeaders headers overlay.heads)) (source head : V) :
    ∃ steps, SourceHeaderRun J headers overlay head source
      (sourceHeaderWhile J headers overlay strict source head).1
      (sourceHeaderWhile J headers overlay strict source head).2 steps := by
  cases current : effectiveHeaders headers overlay.heads source with
  | none =>
    rw [sourceHeaderWhile, current]
    exact ⟨0, SourceHeaderRun.stop ((sourceHeaderGuard_stopped J headers overlay source head).mpr (Or.inl current))⟩
  | some parent =>
    rw [sourceHeaderWhile, current]
    by_cases contains : intervalAncestor J parent head
    · simp only [ite_eq_left contains]
      exact ⟨0, SourceHeaderRun.stop ((sourceHeaderGuard_stopped J headers overlay source head).mpr
        (Or.inr ⟨parent, current, contains⟩))⟩
    · simp only [ite_eq_right contains]
      obtain ⟨steps, run⟩ := sourceHeaderWhile_run J headers overlay strict parent head
      refine ⟨steps + 1, SourceHeaderRun.step
        ((sourceHeaderGuard_value J headers overlay source head).mpr ⟨parent, current, contains⟩) ?_ run⟩
      exact (sourceEffProgram_value headers overlay source).trans current
termination_by J.pre (some source)
decreasing_by exact strict source parent current

@[expose] def sourceHeaderProgram (J : Jungle V) (headers : V → Option V) (overlay : Overlay V)
    (strict : StrictHeaders J (effectiveHeaders headers overlay.heads)) (source head : V) :
    V × List (SourceHeaderEvent V) :=
  let result := sourceHeaderWhile J headers overlay strict source head
  (result.1, [.call .findHeader] ++ result.2)

theorem sourceHeaderProgram_value (J : Jungle V) (headers : V → Option V) (overlay : Overlay V)
    (strict : StrictHeaders J (effectiveHeaders headers overlay.heads)) (source head : V) :
    (sourceHeaderProgram J headers overlay strict source head).1 =
      findLoopHead J (effectiveHeaders headers overlay.heads) strict source head := by
  obtain ⟨steps, run⟩ := sourceHeaderWhile_run J headers overlay strict source head
  exact (findLoopHead_correct J (effectiveHeaders headers overlay.heads) strict source head).2 _ steps
    (sourceHeaderRun_climb J headers overlay head run)

theorem sourceHeaderProgram_operations (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (source head : V) :
    (sourceHeaderProgram I.jungle headers overlay
      (properEffective_strict I.jungle headers overlay proper) source head).2.length ≤
        25 * sourceQueryInspections I headers overlay proper head source := by
  obtain ⟨steps, run⟩ := sourceHeaderWhile_run I.jungle headers overlay
    (properEffective_strict I.jungle headers overlay proper) source head
  have answer := sourceHeaderProgram_value I.jungle headers overlay
    (properEffective_strict I.jungle headers overlay proper) source head
  have climb := sourceHeaderRun_climb I.jungle headers overlay head run
  have literal : (sourceHeaderWhile I.jungle headers overlay
      (properEffective_strict I.jungle headers overlay proper) source head).1 =
        repairQuery I headers overlay proper head source := answer
  rw [literal] at climb
  have inspections := sourceQueryInspections_walk I headers overlay proper head source climb
  have work := sourceHeaderRun_operations I.jungle headers overlay head run
  simp only [sourceHeaderProgram, List.length_append, List.length_cons, List.length_nil]
  rw [inspections]
  omega

/-- A clearing write is present even when its value is zero. The
left disjunction therefore passes and evaluates `eff` and the virtual-root
ancestor test before stopping; it is not the absent-key branch. -/
theorem sourceHeaderGuard_cleared (J : Jungle V) (headers : V → Option V) (overlay : Overlay V)
    (source head : V) (cleared : overlay.heads source = some none) :
    (sourceHeaderGuard J headers overlay source head).1 = false ∧
      (sourceHeaderGuard J headers overlay source head).2 =
        (sourceHeaderLeft headers overlay source).2 ++ sourceEffTrace headers overlay source ++
          (sourceAncestorProgram J none head).2 ++ [.negate] := by
  have left : (sourceHeaderLeft headers overlay source).1 = true :=
    (sourceHeaderLeft_value headers overlay source).mpr (Or.inr (by rw [cleared]; simp))
  refine ⟨(sourceHeaderGuard_stopped J headers overlay source head).mpr
    (Or.inl (by simp [effectiveHeaders, cleared])), ?_⟩
  simp only [sourceHeaderGuard, ite_eq_left left, sourceEffProgram, cleared]

/-- Refine any existing frozen walk to the generated literal body events,
with the SAME answer and number of continuing iterations. -/
theorem sourceHeaderProgram_walk (J : Jungle V) (headers : V → Option V) (overlay : Overlay V)
    (strict : StrictHeaders J (effectiveHeaders headers overlay.heads)) (source head : V)
    {result : V} {steps : Nat}
    (walk : ClimbRun J (effectiveHeaders headers overlay.heads) head source result steps) :
    (sourceHeaderProgram J headers overlay strict source head).1 = result ∧
      ∃ events, SourceHeaderRun J headers overlay head source result events steps ∧
        (sourceHeaderProgram J headers overlay strict source head).2 = [.call .findHeader] ++ events := by
  obtain ⟨actual, run⟩ := sourceHeaderWhile_run J headers overlay strict source head
  have same := climbRun_unique (sourceHeaderRun_climb J headers overlay head run) walk
  refine ⟨same.1, (sourceHeaderWhile J headers overlay strict source head).2, ?_, rfl⟩
  rw [← same.1, ← same.2]
  exact run

variable [DecidableEq V]

/-- `dfs_tree.pred[head] != source and do_isAncestor(head, source)`. -/
@[expose] def sourceBackProgram (I : CollapseInputs V) (source head : V) : Bool × List (SourceHeaderEvent V) :=
  if I.jungle.parent head = some source then
    (false, [.call .backEdge, .parentRead head, .comparison, .returnValue .backEdge])
  else
    let ancestor := sourceAncestorProgram I.jungle (some head) source
    (ancestor.1, [.call .backEdge, .parentRead head, .comparison] ++ ancestor.2 ++ [.returnValue .backEdge])

theorem sourceBackProgram_value (I : CollapseInputs V) (source head : V) :
    (sourceBackProgram I source head).1 = sourceSeedBackTest I source head := by
  apply Bool.eq_iff_iff.mpr
  by_cases parent : I.jungle.parent head = some source
  · simp [sourceBackProgram, sourceSeedBackTest, parent]
  · simp only [sourceBackProgram, ite_eq_right parent, sourceSeedBackTest, decide_eq_true parent,
      Bool.true_and]
    simpa only [decide_eq_true_eq, rootAwareAncestor] using
      sourceAncestorProgram_value I.jungle (some head) source

theorem sourceBackProgram_nonself (I : CollapseInputs V) (source head : V)
    (different : source ≠ head) : (sourceBackProgram I source head).1 = staticBack I source head :=
  (sourceBackProgram_value I source head).trans (sourceSeedBackTest_guard I source head different)

theorem sourceBackProgram_operations (I : CollapseInputs V) (source head : V) :
    (sourceBackProgram I source head).2.length ≤ 16 := by
  have ancestor := sourceAncestorProgram_operations I.jungle (some head) source
  by_cases parent : I.jungle.parent head = some source
  · simp [sourceBackProgram, parent]
  · simp only [sourceBackProgram, ite_eq_right parent, List.length_append, List.length_cons, List.length_nil]
    omega

end LNF.Reducible
