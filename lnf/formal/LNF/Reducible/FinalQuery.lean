module

public import LNF.Reducible.QueryOrder

public section

/-! Final-forest climbs and the actual static processing boundary. The
correspondence is proved for sources in the queried header's subtree.
For arbitrary sources, the query still preserves the subtree validation
predicate. No equality of disjoint future groups is assumed. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

theorem collapseStep_later_query_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state next : CollapseState V) (other head : V)
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some other) < I.jungle.pre (some p))
    (success : collapseStep I state other = some next)
    (later : I.jungle.pre (some other) ≤ I.jungle.pre (some head)) (x : V) (below : I.jungle.Anc head x) :
    findLoopHead I.jungle next.headers
      (stage_strict_headers I.jungle (other :: processed) next
        (collapseStep_invariant I registered processed state next other structureInv previous success)) x head =
    findLoopHead I.jungle state.headers (stage_strict_headers I.jungle processed state structureInv) x head := by
  by_cases seeded : I.vertices.any (staticSeeds I state other) = true
  · rw [collapseStep, if_pos seeded] at success
    cases collected : collectValidate (staticCollection I state other) with
    | none => simp [collected] at success
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at success
      subst next
      apply findLoopHead_later_body_write I.jungle state.headers (captureBody state other body).headers _ _
        (fun v p edge => (structureInv.links v p edge).1) head other body _ _ _ later x below
      · intro v; rfl
      · intro v included
        exact static_body_subtree I state other registered collected included
      · intro v included
        exact (stage_findLoopHead_eq_owner I.jungle processed state members
          (stage_strict_headers I.jungle processed state structureInv) other previous v).trans
          (static_body_representatives I state other registered structureInv.partition collected included)
  · rw [collapseStep, if_neg seeded] at success
    have same := Option.some.inj success
    subst next
    rfl

theorem collapseStages_later_query_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (order processed : List V) (state finalState : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (success : collapseStages I order state = some finalState) (head : V)
    (later : ∀ other, other ∈ order → I.jungle.pre (some other) ≤ I.jungle.pre (some head))
    (x : V) (below : I.jungle.Anc head x) :
    findLoopHead I.jungle finalState.headers
      (stage_strict_headers I.jungle (order.reverse ++ processed) finalState
        (collapseStages_invariant I registered order processed state finalState ordered separated structureInv success)) x head =
    findLoopHead I.jungle state.headers (stage_strict_headers I.jungle processed state structureInv) x head := by
  induction order generalizing processed state with
  | nil =>
    have same : state = finalState := Option.some.inj success
    subst finalState
    rfl
  | cons other rest ih =>
    have sorted := List.pairwise_cons.mp ordered
    have previous := separated other List.mem_cons_self
    cases executed : collapseStep I state other with
    | none => simp [collapseStages, executed] at success
    | some next =>
      have nextStructure := collapseStep_invariant I registered processed state next other structureInv previous executed
      have nextMembers := collapseStep_member_invariant I registered processed state next other structureInv members previous executed
      have nextSeparated : ∀ v, v ∈ rest → ∀ p, p ∈ other :: processed →
          I.jungle.pre (some v) < I.jungle.pre (some p) := by
        intro v included p old
        rcases List.mem_cons.mp old with atHead | past
        · subst p; exact sorted.1 v included
        · exact separated v (List.mem_cons_of_mem other included) p past
      have continued : collapseStages I rest next = some finalState := by
        simpa only [collapseStages, executed] using success
      have laterRest : ∀ v, v ∈ rest → I.jungle.pre (some v) ≤ I.jungle.pre (some head) :=
        fun v included => later v (List.mem_cons_of_mem other included)
      have tailFrame := ih (other :: processed) next sorted.2 nextSeparated nextStructure nextMembers continued laterRest
      exact tailFrame.trans
        (collapseStep_later_query_frame I registered processed state next other head structureInv members previous executed
          (later other List.mem_cons_self) x below)

/-- A successful actual execution supplies a state immediately before each registered stage. -/
theorem collapseStages_boundary (I : CollapseInputs V) (order : List V) (state finalState : CollapseState V)
    (head : V) (included : head ∈ order) (success : collapseStages I order state = some finalState) :
    ∃ history rest before, order = history ++ head :: rest ∧
      collapseStages I history state = some before ∧ collapseStages I (head :: rest) before = some finalState := by
  induction order generalizing state with
  | nil => exact False.elim (List.not_mem_nil included)
  | cons other rest ih =>
    by_cases same : head = other
    · subst other
      exact ⟨[], rest, state, rfl, rfl, success⟩
    · have later : head ∈ rest := (List.mem_cons.mp included).resolve_left same
      cases executed : collapseStep I state other with
      | none => simp [collapseStages, executed] at success
      | some next =>
        have continued : collapseStages I rest next = some finalState := by
          simpa only [collapseStages, executed] using success
        obtain ⟨history, remaining, before, split, prefixRun, suffixRun⟩ := ih next later continued
        refine ⟨other :: history, remaining, before, ?_, ?_, suffixRun⟩
        · simpa only [List.cons_append] using congrArg (List.cons other) split
        · simp only [collapseStages, executed]
          exact prefixRun

/-- The final forest reproduces the actual pre-header owner for sources below that header. -/
theorem collapse_final_query_boundary (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (finalState before : CollapseState V) (head : V) (history rest : List V)
    (success : collapse I = some finalState) (split : reversePreorder I = history ++ head :: rest)
    (prefixRun : collapseStages I history initialState = some before) (x : V) (below : I.jungle.Anc head x) :
    findLoopHead I.jungle finalState.headers (collapse_strict_headers I registered unique success) x head = before.owner x := by
  have ordered := reversePreorder_strict I unique
  rw [split, List.pairwise_append] at ordered
  have historyOrdered := ordered.1
  have suffixOrdered := ordered.2.1
  have cross := ordered.2.2
  have historySeparated : ∀ h, h ∈ history → ∀ p, p ∈ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro h _ p absent; exact False.elim (List.not_mem_nil absent)
  have beforeStructure := collapseStages_invariant I registered history [] initialState before historyOrdered historySeparated
    (initial_stage_invariant I.jungle) prefixRun
  have beforeMembers := collapseStages_member_invariant I registered history [] initialState before historyOrdered historySeparated
    (initial_stage_invariant I.jungle) initial_member_invariant prefixRun
  have suffixSeparated : ∀ h, h ∈ head :: rest → ∀ p, p ∈ history.reverse ++ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro h included p inPast
    have old : p ∈ history := by simpa using inPast
    exact cross p old h included
  have suffixLater : ∀ other, other ∈ head :: rest → I.jungle.pre (some other) ≤ I.jungle.pre (some head) := by
    intro other included
    rcases List.mem_cons.mp included with equal | after
    · subst other; exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp suffixOrdered).1 other after)
  have suffixRun : collapseStages I (head :: rest) before = some finalState := by
    unfold collapse at success
    rw [split, collapseStages_append, prefixRun] at success
    exact success
  have frame := collapseStages_later_query_frame I registered (head :: rest) (history.reverse ++ []) before finalState
    suffixOrdered suffixSeparated beforeStructure beforeMembers suffixRun head suffixLater x below
  exact frame.trans
    (stage_findLoopHead_eq_owner I.jungle (history.reverse ++ []) before beforeMembers
      (stage_strict_headers I.jungle _ before beforeStructure) head
      (suffixSeparated head List.mem_cons_self) x)

/-- Existence, not a caller-supplied correct stage, completes the representative correspondence. -/
theorem collapse_final_query_owner (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {finalState : CollapseState V} (success : collapse I = some finalState)
    (head x : V) (below : I.jungle.Anc head x) :
    ∃ history rest before, reversePreorder I = history ++ head :: rest ∧
      collapseStages I history initialState = some before ∧
      findLoopHead I.jungle finalState.headers (collapse_strict_headers I registered unique success) x head = before.owner x := by
  have included : head ∈ reversePreorder I := (reversePreorder_registered I head).mpr (registered head)
  obtain ⟨history, rest, before, split, prefixRun, _⟩ := collapseStages_boundary I (reversePreorder I) initialState finalState head included success
  exact ⟨history, rest, before, split, prefixRun,
    collapse_final_query_boundary I registered unique finalState before head history rest success split prefixRun x below⟩

omit [DecidableEq V] in
/-- The escape/validation predicate is preserved even for disjoint future groups. -/
theorem findLoopHead_subtree_iff (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (links : ∀ v p, headers v = some p → J.Anc p v) (x head : V) :
    J.Anc head (findLoopHead J headers strict x head) ↔ J.Anc head x := by
  constructor
  · intro below
    obtain ⟨_, run, _⟩ := findLoopHead_run J headers strict x head
    exact ancestor_trans below (climbRun_subtree links run)
  · exact findLoopHead_of_subtree J headers strict links x head

omit [DecidableEq V] in
/-- Every other stopping element on the chain is at or above the returned one. -/
theorem climbRun_first_stopped {J : Jungle V} {headers : V → Option V} {head x result : V} {n : Nat}
    (run : ClimbRun J headers head x result n) (y : V)
    (history : Reach (HeaderEdge headers) y x) (stopped : ClimbStopped J headers head y) :
    Reach (HeaderEdge headers) y result := by
  induction run generalizing y with
  | stop _ => exact history
  | @step v p result n current continues previous ih =>
    cases history with
    | refl => exact False.elim (climb_stop_disjoint stopped current continues)
    | @tail q _ before edge =>
      have same : q = p := header_parent_unique headers q p v edge current
      subst q
      exact ih y before stopped

omit [DecidableEq V] in
theorem findLoopHead_headers_congr (J : Jungle V) (headers other : V → Option V)
    (strict : StrictHeaders J headers) (otherStrict : StrictHeaders J other) (same : headers = other) (x head : V) :
    findLoopHead J headers strict x head = findLoopHead J other otherStrict x head := by
  cases same
  rfl

/-- Full maintained-state query specification with the actual stage witness. -/
theorem maintained_findLoopHead_spec (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state) (x head : V) :
    let strict := maintained_strict_headers I registered unique state forest
    let result := findLoopHead I.jungle state.headers strict x head
    (∃ n, ClimbRun I.jungle state.headers head x result n) ∧
      ClimbStopped I.jungle state.headers head result ∧ Reach (HeaderEdge state.headers) result x ∧
      (∀ y, Reach (HeaderEdge state.headers) y x → ClimbStopped I.jungle state.headers head y →
        Reach (HeaderEdge state.headers) y result) ∧
      (I.jungle.Anc head result ↔ I.jungle.Anc head x) ∧
      (I.jungle.Anc head x → ∃ history rest before,
        reversePreorder I = history ++ head :: rest ∧ collapseStages I history initialState = some before ∧ result = before.owner x) := by
  dsimp only
  let strict := maintained_strict_headers I registered unique state forest
  obtain ⟨n, run, _⟩ := findLoopHead_run I.jungle state.headers strict x head
  have links := (forest_exact_dominance_nested I registered unique state forest).ancestry
  refine ⟨⟨n, run⟩, climbRun_stopped run, climbRun_header_path run,
    climbRun_first_stopped run, findLoopHead_subtree_iff I.jungle state.headers strict links x head, ?_⟩
  intro below
  obtain ⟨finalState, success, headers, _⟩ := forest
  obtain ⟨history, rest, before, split, prefixRun, owner⟩ := collapse_final_query_owner I registered unique success head x below
  refine ⟨history, rest, before, split, prefixRun, ?_⟩
  exact (findLoopHead_headers_congr I.jungle state.headers finalState.headers _ _ headers x head).trans owner

end LNF.Reducible