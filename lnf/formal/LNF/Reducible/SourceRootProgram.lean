module

public import LNF.Reducible.SourceParentProgram

public section

/-! A source cursor interleaves the parent/seen while-loop with the SAME
instrumented queries. Rejection stops before the next parent read. The
finite cursor budget is derived from structural parent depths. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive SourceRootCursor (V : Type u) where
  | parents : List (Option V) → SourceRootCursor V
  | climb : Option V → List (Option V) → SourceRootCursor V

@[expose] def sourceRootCursorBudget (J : Jungle V) : SourceRootCursor V → Nat
  | .parents starts => vertexWeightSum (fun parent => 2 * parentDepth J parent + 3) starts
  | .climb current starts => vertexWeightSum (fun parent => 2 * parentDepth J parent + 3) starts +
      2 * parentDepth J current + 1

/-- The complete query schedule determined by graph parents and the
shared seen set. Actual execution may stop at a rejected prefix. -/
@[expose] def sourceRootCursorQueries (J : Jungle V) (cursor : SourceRootCursor V) (seen : List V) : List V :=
  match cursor with
  | .parents [] => []
  | .parents (parent :: rest) => sourceRootCursorQueries J (.climb parent rest) seen
  | .climb none rest => sourceRootCursorQueries J (.parents rest) seen
  | .climb (some head) rest =>
    if head ∈ seen then sourceRootCursorQueries J (.parents rest) seen
    else head :: sourceRootCursorQueries J (.climb (J.parent head) rest) (head :: seen)
termination_by sourceRootCursorBudget J cursor
decreasing_by
  all_goals simp only [sourceRootCursorBudget, vertexWeightSum_cons]
  all_goals first | omega | (rw [parentDepth_some]; omega)

theorem sourceRootCursorQueries_seen_congr (J : Jungle V) (cursor : SourceRootCursor V)
    (left right : List V) (same : ∀ node, node ∈ left ↔ node ∈ right) :
    sourceRootCursorQueries J cursor left = sourceRootCursorQueries J cursor right := by
  cases cursor with
  | parents starts =>
    cases starts with
    | nil => rw [sourceRootCursorQueries, sourceRootCursorQueries]
    | cons parent rest =>
      rw [sourceRootCursorQueries, sourceRootCursorQueries]
      exact sourceRootCursorQueries_seen_congr J (.climb parent rest) left right same
  | climb current rest =>
    cases current with
    | none =>
      rw [sourceRootCursorQueries, sourceRootCursorQueries]
      exact sourceRootCursorQueries_seen_congr J (.parents rest) left right same
    | some head =>
      rw [sourceRootCursorQueries, sourceRootCursorQueries]
      by_cases visited : head ∈ left
      · simp only [ite_eq_left visited, ite_eq_left ((same head).mp visited)]
        exact sourceRootCursorQueries_seen_congr J (.parents rest) left right same
      · have fresh : head ∉ right := fun included => visited ((same head).mpr included)
        simp only [ite_eq_right visited, ite_eq_right fresh]
        apply congrArg (List.cons head)
        exact sourceRootCursorQueries_seen_congr J (.climb (J.parent head) rest) (head :: left) (head :: right)
          (fun node => by simp only [List.mem_cons, same node])
termination_by sourceRootCursorBudget J cursor
decreasing_by
  all_goals simp only [sourceRootCursorBudget, vertexWeightSum_cons]
  all_goals first | omega | (rw [parentDepth_some]; omega)

theorem sourceRootCursorQueries_climb (J : Jungle V) (current : Option V)
    (starts : List (Option V)) (seen : List V) :
    sourceRootCursorQueries J (.climb current starts) seen =
      freshAncestors J current seen ++
        sourceRootCursorQueries J (.parents starts) (freshAncestors J current seen ++ seen) := by
  cases current with
  | none => simp only [sourceRootCursorQueries, freshAncestors_none, List.nil_append]
  | some head =>
    by_cases visited : head ∈ seen
    · simp only [sourceRootCursorQueries, ite_eq_left visited, freshAncestors_seen J head seen visited, List.nil_append]
    · rw [sourceRootCursorQueries, ite_eq_right visited, freshAncestors_step J head seen visited,
        sourceRootCursorQueries_climb J (J.parent head) starts (head :: seen)]
      simp only [List.cons_append]
      apply congrArg (List.cons head)
      apply congrArg (List.append (freshAncestors J (J.parent head) (head :: seen)))
      apply sourceRootCursorQueries_seen_congr
      intro node
      simp only [List.mem_append, List.mem_cons]
      constructor <;> intro included
      · rcases included with tail | same | old
        · exact Or.inr (Or.inl tail)
        · exact Or.inl same
        · exact Or.inr (Or.inr old)
      · rcases included with same | tail | old
        · exact Or.inr (Or.inl same)
        · exact Or.inl tail
        · exact Or.inr (Or.inr old)
termination_by parentDepth J current
decreasing_by rw [parentDepth_some]; omega

theorem sourceRootCursorQueries_parents (J : Jungle V) (starts : List (Option V)) (seen : List V) :
    sourceRootCursorQueries J (.parents starts) seen = sharedAncestorWalks J (starts.filterMap id) seen := by
  induction starts generalizing seen with
  | nil => simp only [sourceRootCursorQueries, List.filterMap_nil, sharedAncestorWalks]
  | cons parent rest ih =>
    rw [sourceRootCursorQueries, sourceRootCursorQueries_climb]
    cases parent with
    | none => simpa only [freshAncestors_none, List.nil_append, List.filterMap_cons, id_eq] using ih seen
    | some node =>
      rw [ih, List.filterMap_cons]
      rfl

theorem sourceRootCursorQueries_nodup (J : Jungle V) (starts : List (Option V)) :
    (sourceRootCursorQueries J (.parents starts) []).Nodup := by
  rw [sourceRootCursorQueries_parents]
  exact sharedAncestorWalks_nodup J _ [] (by intro node included; exact False.elim (List.not_mem_nil included))

theorem sourceRootCursorQueries_represents (J : Jungle V) (lookup : V → Option (Option (Option V)))
    (representation : SourceParentDictionary J lookup) (vertices moved : List V)
    (registered : ∀ node, node ∈ vertices) (unique : vertices.Nodup)
    (starts : List (Option V)) (enumeration : starts.Perm (sourceParentsProgram lookup moved).1) :
    (sourceRootCursorQueries J (.parents starts) []).Perm (reattachmentCandidates J vertices moved) := by
  have parents := (enumeration.filterMap id).trans (sourceParentsProgram_represents J lookup representation vertices moved registered unique)
  apply (List.perm_ext_iff_of_nodup (sourceRootCursorQueries_nodup J starts)
    (reattachmentCandidates_nodup J vertices moved)).mpr
  intro node
  rw [sourceRootCursorQueries_parents, reattachmentCandidates]
  have closed : SeenClosed J [] := by intro other absent; exact False.elim (List.not_mem_nil absent)
  rw [sharedAncestorWalks_exact J _ [] closed, sharedAncestorWalks_exact J _ [] closed]
  simp only [parents.mem_iff]

abbrev SourceQueryRows (V : Type u) := List (Option V × List V × List V × List (V × List V × List V))
abbrev SourceQueryEnvelopes (V : Type u) := List (Option V × List V)

theorem sourceRepairProgramRun_generic_exists (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (flags : List Bool) (candidates : List V) (lengths : flags.length = candidates.length)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    ∃ rows envelopes result events,
      SourceRepairProgramRun I registered headers incoming representation flags candidates overlay proper rows envelopes result events := by
  obtain ⟨rows, envelopes, walks, result, physical⟩ := sourceRepairPhysicalTraceRun_exists I registered headers incoming representation candidates overlay proper
  obtain ⟨records, decorated⟩ := sourceSeedProgramDecoration_exists I registered headers incoming representation physical flags lengths
  obtain ⟨primitives, expanded⟩ := sourceSeedPrimitiveDecoration_exists I registered headers incoming representation decorated
  obtain ⟨literalRows, events, run⟩ := sourceRepairProgramRun_exists I registered headers incoming representation expanded
  exact ⟨literalRows, envelopes, result, events, run⟩

theorem sourceRepairProgramRun_result_proper (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (Overlay V)}
    {events : List (List (SourceRepairEvent V))}
    (run : SourceRepairProgramRun I registered headers incoming representation flags candidates overlay proper rows envelopes result events)
    (next : Overlay V) (success : result = some next) : ProperEffective I.jungle headers next := by
  induction run with
  | done overlay proper => have same := Option.some.inj success; subst next; exact proper
  | seedless _ _ _ _ _ _ ih => exact ih success
  | rejected => cases success
  | collected _ _ _ _ _ _ _ ih => exact ih success

theorem sourceRepairProgramRun_single_rows (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (flag : Bool) (head : V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (Overlay V)}
    {events : List (List (SourceRepairEvent V))}
    (run : SourceRepairProgramRun I registered headers incoming representation [flag] [head] overlay proper rows envelopes result events) :
    rows.length = 1 := by
  have bound := (sourceRepairProgramRun_rows I registered headers incoming representation run).2
  cases run <;> simp_all

inductive SourceRootEvent (V : Type u) where
  | parentSlot : Option V → SourceRootEvent V
  | assignHeader : SourceRootEvent V
  | parentsStop : SourceRootEvent V
  | pythonNoneTest : SourceRootEvent V
  | zeroTest : SourceRootEvent V
  | seenContains : V → SourceRootEvent V
  | seenAdd : V → SourceRootEvent V
  | querySlot : V → SourceRootEvent V
  | parentRead : V → SourceRootEvent V
  | rejectReturn : SourceRootEvent V

def sourceRootGuardEvents (head : V) : List (SourceRootEvent V) :=
  [.pythonNoneTest, .zeroTest, .seenContains head]

inductive SourceRootQueryProgramRun (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true) :
    SourceRootCursor V → List V → (overlay : Overlay V) → ProperEffective I.jungle headers overlay →
      SourceQueryRows V → SourceQueryEnvelopes V → Option (Overlay V) →
      List (List (SourceRepairEvent V)) → List (SourceRootEvent V) → Prop where
  | done (seen : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
      SourceRootQueryProgramRun I registered headers incoming representation (.parents []) seen overlay proper
        [] [] (some overlay) [] [.parentsStop]
  | start {parent : Option V} {rest : List (Option V)} {seen : List V}
      {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay} {rows envelopes result queries events} :
      SourceRootQueryProgramRun I registered headers incoming representation (.climb parent rest) seen overlay proper
        rows envelopes result queries events →
      SourceRootQueryProgramRun I registered headers incoming representation (.parents (parent :: rest)) seen overlay proper
        rows envelopes result queries ([.parentSlot parent, .assignHeader] ++ events)
  | virtual {rest : List (Option V)} {seen : List V}
      {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay} {rows envelopes result queries events} :
      SourceRootQueryProgramRun I registered headers incoming representation (.parents rest) seen overlay proper
        rows envelopes result queries events →
      SourceRootQueryProgramRun I registered headers incoming representation (.climb none rest) seen overlay proper
        rows envelopes result queries ([.pythonNoneTest, .zeroTest] ++ events)
  | visited {head : V} {rest : List (Option V)} {seen : List V}
      {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay} {rows envelopes result queries events} :
      head ∈ seen →
      SourceRootQueryProgramRun I registered headers incoming representation (.parents rest) seen overlay proper
        rows envelopes result queries events →
      SourceRootQueryProgramRun I registered headers incoming representation (.climb (some head) rest) seen overlay proper
        rows envelopes result queries (sourceRootGuardEvents head ++ events)
  | rejected {head : V} (rest : List (Option V)) {seen : List V}
      {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay} {rows envelopes queries} :
      head ∉ seen →
      SourceRepairProgramRun I registered headers incoming representation [false] [head] overlay proper rows envelopes none queries →
      SourceRootQueryProgramRun I registered headers incoming representation (.climb (some head) rest) seen overlay proper
        rows envelopes none queries (sourceRootGuardEvents head ++ [.seenAdd head, .querySlot head, .rejectReturn])
  | continued {head : V} {rest : List (Option V)} {seen : List V}
      {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay} {qrows qenv qevents next}
      {rows envelopes result queries events} (fresh : head ∉ seen)
      (query : SourceRepairProgramRun I registered headers incoming representation [false] [head] overlay proper qrows qenv (some next) qevents) :
      SourceRootQueryProgramRun I registered headers incoming representation (.climb (I.jungle.parent head) rest) (head :: seen) next
        (sourceRepairProgramRun_result_proper I registered headers incoming representation query next rfl)
        rows envelopes result queries events →
      SourceRootQueryProgramRun I registered headers incoming representation (.climb (some head) rest) seen overlay proper
        (qrows ++ rows) (qenv ++ envelopes) result (qevents ++ queries)
        (sourceRootGuardEvents head ++ [.seenAdd head, .querySlot head, .parentRead head, .assignHeader] ++ events)

theorem sourceRootQueryProgramRun_exists (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (cursor : SourceRootCursor V) (seen : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    ∃ rows envelopes result queries events,
      SourceRootQueryProgramRun I registered headers incoming representation cursor seen overlay proper rows envelopes result queries events := by
  cases cursor with
  | parents starts =>
    cases starts with
    | nil => exact ⟨[], [], some overlay, [], [.parentsStop], SourceRootQueryProgramRun.done seen overlay proper⟩
    | cons parent rest =>
      obtain ⟨rows, envelopes, result, queries, events, run⟩ := sourceRootQueryProgramRun_exists I registered headers incoming representation (.climb parent rest) seen overlay proper
      exact ⟨_, _, _, _, _, SourceRootQueryProgramRun.start run⟩
  | climb current rest =>
    cases current with
    | none =>
      obtain ⟨rows, envelopes, result, queries, events, run⟩ := sourceRootQueryProgramRun_exists I registered headers incoming representation (.parents rest) seen overlay proper
      exact ⟨_, _, _, _, _, SourceRootQueryProgramRun.virtual run⟩
    | some head =>
      by_cases visited : head ∈ seen
      · obtain ⟨rows, envelopes, result, queries, events, run⟩ := sourceRootQueryProgramRun_exists I registered headers incoming representation (.parents rest) seen overlay proper
        exact ⟨_, _, _, _, _, SourceRootQueryProgramRun.visited visited run⟩
      · obtain ⟨qrows, qenv, outcome, qevents, query⟩ := sourceRepairProgramRun_generic_exists I registered headers incoming representation [false] [head] rfl overlay proper
        cases outcome with
        | none => exact ⟨_, _, _, _, _, SourceRootQueryProgramRun.rejected rest visited query⟩
        | some next =>
          obtain ⟨rows, envelopes, result, queries, events, run⟩ := sourceRootQueryProgramRun_exists I registered headers incoming representation
            (.climb (I.jungle.parent head) rest) (head :: seen) next
            (sourceRepairProgramRun_result_proper I registered headers incoming representation query next rfl)
          exact ⟨_, _, _, _, _, SourceRootQueryProgramRun.continued visited query run⟩
termination_by sourceRootCursorBudget I.jungle cursor
decreasing_by
  all_goals simp only [sourceRootCursorBudget, vertexWeightSum_cons]
  all_goals first | omega | (rw [parentDepth_some]; omega)

theorem sourceRepairProgramRun_append (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {leftFlags rightFlags : List Bool} {leftCandidates rightCandidates : List V}
    {overlay next : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {nextProper : ProperEffective I.jungle headers next}
    {leftRows rightRows : SourceQueryRows V} {leftEnv rightEnv : SourceQueryEnvelopes V}
    {leftResult result : Option (Overlay V)} {leftEvents rightEvents : List (List (SourceRepairEvent V))}
    (left : SourceRepairProgramRun I registered headers incoming representation leftFlags leftCandidates overlay proper leftRows leftEnv leftResult leftEvents)
    (success : leftResult = some next)
    (right : SourceRepairProgramRun I registered headers incoming representation rightFlags rightCandidates next nextProper rightRows rightEnv result rightEvents) :
    SourceRepairProgramRun I registered headers incoming representation (leftFlags ++ rightFlags) (leftCandidates ++ rightCandidates)
      overlay proper (leftRows ++ rightRows) (leftEnv ++ rightEnv) result (leftEvents ++ rightEvents) := by
  induction left with
  | done overlay proper =>
    have same := Option.some.inj success
    subst next
    exact right
  | seedless flag order enumeration empty walks tail ih =>
    exact SourceRepairProgramRun.seedless flag order enumeration empty walks (ih success)
  | rejected => cases success
  | collected flag order enumeration active walks collection tail ih =>
    exact SourceRepairProgramRun.collected flag order enumeration active walks collection (ih success)

theorem sourceRepairProgramRun_rejected_append (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (Overlay V)} {events : List (List (SourceRepairEvent V))}
    (run : SourceRepairProgramRun I registered headers incoming representation flags candidates overlay proper rows envelopes result events)
    (failure : result = none)
    (laterFlags : List Bool) (laterCandidates : List V) :
    SourceRepairProgramRun I registered headers incoming representation (flags ++ laterFlags) (candidates ++ laterCandidates)
      overlay proper rows envelopes none events := by
  induction run with
  | done => cases failure
  | seedless flag order enumeration empty walks tail ih =>
    exact SourceRepairProgramRun.seedless flag order enumeration empty walks (ih failure)
  | rejected flag flags order enumeration active walks collection =>
    exact SourceRepairProgramRun.rejected flag (flags ++ laterFlags) order enumeration active walks collection
  | collected flag order enumeration active walks collection tail ih =>
    exact SourceRepairProgramRun.collected flag order enumeration active walks collection (ih failure)

/-- Flattening preserves EVERY actual primitive query row and outcome;
the cursor control does not pre-read parents after a rejected query. -/
theorem sourceRootQueryProgramRun_queries (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {cursor : SourceRootCursor V} {seen : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (Overlay V)}
    {queries : List (List (SourceRepairEvent V))} {events : List (SourceRootEvent V)}
    (run : SourceRootQueryProgramRun I registered headers incoming representation cursor seen overlay proper rows envelopes result queries events) :
    SourceRepairProgramRun I registered headers incoming representation
      (List.replicate (sourceRootCursorQueries I.jungle cursor seen).length false)
      (sourceRootCursorQueries I.jungle cursor seen) overlay proper rows envelopes result queries := by
  induction run with
  | done seen overlay proper =>
    rw [sourceRootCursorQueries]
    exact SourceRepairProgramRun.done overlay proper
  | start tail ih => rw [sourceRootCursorQueries]; exact ih
  | virtual tail ih => rw [sourceRootCursorQueries]; exact ih
  | visited visited tail ih => rw [sourceRootCursorQueries, ite_eq_left visited]; exact ih
  | @rejected head rest seen overlay proper rows envelopes queries fresh query =>
    rw [sourceRootCursorQueries, ite_eq_right fresh]
    have extended := sourceRepairProgramRun_rejected_append I registered headers incoming representation query rfl
      (List.replicate (sourceRootCursorQueries I.jungle (.climb (I.jungle.parent head) rest) (head :: seen)).length false)
      (sourceRootCursorQueries I.jungle (.climb (I.jungle.parent head) rest) (head :: seen))
    simpa only [List.length_cons, List.replicate_succ, List.singleton_append] using extended
  | continued fresh query tail ih =>
    rw [sourceRootCursorQueries, ite_eq_right fresh]
    have combined := sourceRepairProgramRun_append I registered headers incoming representation query rfl ih
    simpa only [List.length_cons, List.replicate_succ, List.singleton_append] using combined

@[expose] def sourceRootControlAllowance : SourceRootCursor V → Nat
  | .parents starts => 1 + 5 * starts.length
  | .climb _ starts => 4 + 5 * starts.length

theorem sourceRootQueryProgramRun_control_work (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {cursor : SourceRootCursor V} {seen : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (Overlay V)}
    {queries : List (List (SourceRepairEvent V))} {events : List (SourceRootEvent V)}
    (run : SourceRootQueryProgramRun I registered headers incoming representation cursor seen overlay proper rows envelopes result queries events) :
    events.length ≤ sourceRootControlAllowance cursor + 7 * rows.length := by
  induction run with
  | done => simp [sourceRootControlAllowance]
  | start tail ih =>
    simp only [sourceRootControlAllowance, List.length_append, List.length_cons, List.length_nil] at *
    omega
  | virtual tail ih =>
    simp only [sourceRootControlAllowance, List.length_append, List.length_cons, List.length_nil] at *
    omega
  | visited visited tail ih =>
    simp only [sourceRootControlAllowance, sourceRootGuardEvents, List.length_append, List.length_cons, List.length_nil] at *
    omega
  | rejected rest fresh query =>
    have one := sourceRepairProgramRun_single_rows I registered headers incoming representation false _ _ _ query
    simp only [sourceRootControlAllowance, sourceRootGuardEvents, List.length_append, List.length_cons, List.length_nil]
    omega
  | continued fresh query tail ih =>
    have one := sourceRepairProgramRun_single_rows I registered headers incoming representation false _ _ _ query
    simp only [sourceRootControlAllowance, sourceRootGuardEvents, List.length_append, List.length_cons, List.length_nil] at *
    omega

theorem sourceRootQueryProgramRun_parent_work (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (lookup : V → Option (Option (Option V))) (parentRepresentation : SourceParentDictionary I.jungle lookup)
    (vertices moved : List V) (complete : ∀ node, node ∈ vertices) (unique : vertices.Nodup)
    (starts : List (Option V)) (enumeration : starts.Perm (sourceParentsProgram lookup moved).1)
    {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (Overlay V)}
    {queries : List (List (SourceRepairEvent V))} {events : List (SourceRootEvent V)}
    (run : SourceRootQueryProgramRun I registered headers incoming representation (.parents starts) [] overlay proper rows envelopes result queries events) :
    rows.length ≤ vertices.length ∧ events.length ≤ 1 + 5 * moved.length + 7 * vertices.length := by
  have flattened := sourceRootQueryProgramRun_queries I registered headers incoming representation run
  have rowsBound := (sourceRepairProgramRun_rows I registered headers incoming representation flattened).2
  have schedule := sourceRootCursorQueries_represents I.jungle lookup parentRepresentation vertices moved complete unique starts enumeration
  have scheduleLength := schedule.length_eq
  have candidates := reattachmentCandidates_length_le_vertices I.jungle vertices moved complete
  have parentBound := sourceParentsProgram_length lookup moved
  have parentCount := enumeration.length_eq
  have controls := sourceRootQueryProgramRun_control_work I registered headers incoming representation run
  simp only [sourceRootControlAllowance] at controls
  have rowCount : rows.length ≤ vertices.length := by omega
  exact ⟨rowCount, by omega⟩

end LNF.Reducible
