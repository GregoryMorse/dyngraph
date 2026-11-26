module

public import LNF.Reducible.InteriorQuery
import LNF.Reducible.CollectFrames

public section

/-! Actual static-boundary certificates and primitive interior-link frames.
Every prefix/suffix witness and stage invariant is obtained from the total
collapse execution. A repair overlay needs only matching proper-descendant
links to reproduce all pre-header owners below that header. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

theorem collapseStep_interior_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state next : CollapseState V) (other head : V)
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (success : collapseStep I state other = some next)
    (later : I.jungle.pre (some other) ≤ I.jungle.pre (some head)) :
    InteriorLinksAgree I.jungle state.headers next.headers head := by
  by_cases seeded : I.vertices.any (staticSeeds I state other) = true
  · rw [collapseStep, if_pos seeded] at success
    cases collected : collectValidate (staticCollection I state other) with
    | none => simp [collected] at success
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at success
      subst next
      intro v _ p inner different
      have insideRank := proper_ancestor_pre_lt inner different
      have notOther : other ≠ p := by
        intro same
        subst other
        omega
      by_cases included : v ∈ body
      · have unassigned := captured_member_unassigned state body members.roots
          (fun k inBody => static_body_representatives I state other registered structureInv.partition collected inBody) v included
        have newValue := capture_header_exact state other body v included
        simp [unassigned, newValue, notOther]
      · rw [capture_headers_frame state other body v included]
  · rw [collapseStep, if_neg seeded] at success
    have same := Option.some.inj success
    subst next
    exact interiorLinksAgree_refl _ _ _

theorem collapseStages_interior_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (order processed : List V) (state finalState : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (success : collapseStages I order state = some finalState) (head : V)
    (later : ∀ other, other ∈ order → I.jungle.pre (some other) ≤ I.jungle.pre (some head)) :
    InteriorLinksAgree I.jungle state.headers finalState.headers head := by
  induction order generalizing processed state with
  | nil =>
    have same := Option.some.inj success
    subst finalState
    exact interiorLinksAgree_refl _ _ _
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
      exact interiorLinksAgree_trans I.jungle state.headers next.headers finalState.headers head
        (collapseStep_interior_frame I registered processed state next other head structureInv members executed
          (later other List.mem_cons_self))
        (ih (other :: processed) next sorted.2 nextSeparated nextStructure nextMembers continued laterRest)

/-- The caller supplies a real execution prefix, not its desired stage invariant. -/
theorem collapse_boundary_invariants (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (before : CollapseState V) (head : V) (history rest : List V)
    (split : reversePreorder I = history ++ head :: rest)
    (prefixRun : collapseStages I history initialState = some before) :
    StageInvariant I.jungle history.reverse before ∧ MemberInvariant history.reverse before ∧
      ∀ p, p ∈ history.reverse → I.jungle.pre (some head) < I.jungle.pre (some p) := by
  have ordered := reversePreorder_strict I unique
  rw [split, List.pairwise_append] at ordered
  have emptySeparated : ∀ h, h ∈ history → ∀ p, p ∈ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro _ _ p absent
    exact False.elim (List.not_mem_nil absent)
  have structureInv := collapseStages_invariant I registered history [] initialState before ordered.1 emptySeparated
    (initial_stage_invariant I.jungle) prefixRun
  have members := collapseStages_member_invariant I registered history [] initialState before ordered.1 emptySeparated
    (initial_stage_invariant I.jungle) initial_member_invariant prefixRun
  refine ⟨by simpa using structureInv, by simpa using members, ?_⟩
  intro p included
  have inHistory : p ∈ history := by simpa using included
  exact ordered.2.2 p inHistory head List.mem_cons_self

/-- Interior links survive the actual suffix, including the queried head itself. -/
theorem collapse_final_interior_boundary (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (finalState before : CollapseState V) (head : V) (history rest : List V)
    (success : collapse I = some finalState) (split : reversePreorder I = history ++ head :: rest)
    (prefixRun : collapseStages I history initialState = some before) :
    InteriorLinksAgree I.jungle before.headers finalState.headers head := by
  have ordered := reversePreorder_strict I unique
  rw [split, List.pairwise_append] at ordered
  have beforeInv := collapse_boundary_invariants I registered unique before head history rest split prefixRun
  have suffixRun : collapseStages I (head :: rest) before = some finalState := by
    unfold collapse at success
    rw [split, collapseStages_append, prefixRun] at success
    exact success
  have separated : ∀ h, h ∈ head :: rest → ∀ p, p ∈ history.reverse →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro h included p old
    have inHistory : p ∈ history := by simpa using old
    exact ordered.2.2 p inHistory h included
  have later : ∀ other, other ∈ head :: rest → I.jungle.pre (some other) ≤ I.jungle.pre (some head) := by
    intro other included
    rcases List.mem_cons.mp included with same | inRest
    · subst other; exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp ordered.2.1).1 other inRest)
  exact collapseStages_interior_frame I registered (head :: rest) history.reverse before finalState
    ordered.2.1 separated beforeInv.1 beforeInv.2.1 suffixRun head later

/-- The primitive relation transports every subtree query to one actual boundary witness. -/
theorem repairQuery_actual_boundary (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (finalState : CollapseState V) (success : collapse I = some finalState)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    (same : InteriorLinksAgree I.jungle (effectiveHeaders headers overlay.heads) finalState.headers head) :
    ∃ history rest before, reversePreorder I = history ++ head :: rest ∧
      collapseStages I history initialState = some before ∧
      ∀ x, I.jungle.Anc head x → repairQuery I headers overlay proper head x = before.owner x := by
  have included : head ∈ reversePreorder I := (reversePreorder_registered I head).mpr (registered head)
  obtain ⟨history, rest, before, split, prefixRun, _⟩ :=
    collapseStages_boundary I (reversePreorder I) initialState finalState head included success
  have beforeInv := collapse_boundary_invariants I registered unique before head history rest split prefixRun
  have interior := collapse_final_interior_boundary I registered unique finalState before head history rest success split prefixRun
  refine ⟨history, rest, before, split, prefixRun, ?_⟩
  intro x below
  exact repairQuery_stage_owner I headers overlay proper history.reverse before beforeInv.1 beforeInv.2.1 head beforeInv.2.2
    (interiorLinksAgree_trans I.jungle _ _ _ head same (interiorLinksAgree_symm I.jungle _ _ head interior)) x below

theorem collapseStep_body_frame (I : CollapseInputs V) (state next : CollapseState V) (head other : V)
    (different : head ≠ other) (success : collapseStep I state other = some next) :
    next.bodies head = state.bodies head := by
  by_cases seeded : I.vertices.any (staticSeeds I state other) = true
  · rw [collapseStep, if_pos seeded] at success
    cases collected : collectValidate (staticCollection I state other) with
    | none => simp [collected] at success
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at success
      subst next
      simp [captureBody, different]
  · rw [collapseStep, if_neg seeded] at success
    have same := Option.some.inj success
    subst next
    rfl

theorem collapseStages_body_frame (I : CollapseInputs V) (order : List V) (state finalState : CollapseState V)
    (head : V) (absent : head ∉ order) (success : collapseStages I order state = some finalState) :
    finalState.bodies head = state.bodies head := by
  induction order generalizing state with
  | nil => exact congrArg (fun stage => stage.bodies head) (Option.some.inj success).symm
  | cons other rest ih =>
    have different : head ≠ other := by
      intro same
      subst other
      exact absent List.mem_cons_self
    have restAbsent : head ∉ rest := fun member => absent (List.mem_cons_of_mem other member)
    cases executed : collapseStep I state other with
    | none => simp [collapseStages, executed] at success
    | some next =>
      have continued : collapseStages I rest next = some finalState := by
        simpa only [collapseStages, executed] using success
      exact (ih next restAbsent continued).trans (collapseStep_body_frame I state next head other different executed)

/-- Stored direct body equals the actual boundary collector result, even when seedless. -/
theorem collapse_boundary_collected_body (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (finalState before : CollapseState V) (head : V) (history rest : List V)
    (success : collapse I = some finalState) (split : reversePreorder I = history ++ head :: rest)
    (prefixRun : collapseStages I history initialState = some before) :
    collectValidate (staticCollection I before head) = some (finalState.bodies head) := by
  have ordered := reversePreorder_strict I unique
  rw [split, List.pairwise_append] at ordered
  have beforeInv := collapse_boundary_invariants I registered unique before head history rest split prefixRun
  have headNotHistory : head ∉ history.reverse := by
    intro included
    exact Nat.lt_irrefl _ (beforeInv.2.2 head included)
  have headNotRest : head ∉ rest := by
    intro included
    exact Nat.lt_irrefl _ ((List.pairwise_cons.mp ordered.2.1).1 head included)
  have suffixRun : collapseStages I (head :: rest) before = some finalState := by
    unfold collapse at success
    rw [split, collapseStages_append, prefixRun] at success
    exact success
  cases executed : collapseStep I before head with
  | none => simp [collapseStages, executed] at suffixRun
  | some next =>
    have continued : collapseStages I rest next = some finalState := by
      simpa only [collapseStages, executed] using suffixRun
    have bodyFrame := collapseStages_body_frame I rest next finalState head headNotRest continued
    by_cases seeded : I.vertices.any (staticSeeds I before head) = true
    · have step := executed
      rw [collapseStep, if_pos seeded] at step
      cases collected : collectValidate (staticCollection I before head) with
      | none => simp [collected] at step
      | some body =>
        simp only [collected, Option.map_some, Option.some.injEq] at step
        subst next
        have stored : finalState.bodies head = body := by simpa [captureBody] using bodyFrame
        rw [stored]
    · have step := executed
      rw [collapseStep, if_neg seeded] at step
      have same := Option.some.inj step
      subst next
      have stored : finalState.bodies head = [] := bodyFrame.trans
        (fresh_header_body_empty history.reverse before beforeInv.2.1 head headNotHistory)
      rw [stored]
      exact collect_seedless _ registered (Bool.eq_false_iff.mpr seeded)

/-- A successful prefix has the entry invariant even when its deferred
suffix may reject. The full order supplies coverage, not suffix success. -/
theorem collapseStages_prefix_entry_invariant (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (order deferred processed : List V)
    (state before : CollapseState V)
    (ordered : (order ++ deferred).Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order ++ deferred → ∀ p, p ∈ processed →
      I.jungle.pre (some h) < I.jungle.pre (some p))
    (covered : ∀ v, v ∈ processed ∨ v ∈ order ++ deferred)
    (structureInv : StageInvariant I.jungle processed state)
    (entryInv : EntryInvariant I processed state)
    (success : collapseStages I order state = some before) :
    EntryInvariant I (order.reverse ++ processed) before := by
  induction order generalizing processed state with
  | nil =>
    have same := Option.some.inj success
    subst before
    simpa using entryInv
  | cons h rest ih =>
    have sorted := List.pairwise_cons.mp ordered
    have previous := separated h List.mem_cons_self
    have completeBefore := order_covers_before I h (rest ++ deferred) processed covered sorted.1
    cases executed : collapseStep I state h with
    | none => simp [collapseStages, executed] at success
    | some next =>
      have nextStructure := collapseStep_invariant I registered processed state next h structureInv previous executed
      have nextEntry := collapseStep_entry_invariant I registered processed state next h structureInv entryInv
        previous completeBefore executed
      have nextSeparated : ∀ v, v ∈ rest ++ deferred → ∀ p, p ∈ h :: processed →
          I.jungle.pre (some v) < I.jungle.pre (some p) := by
        intro v included p old
        rcases List.mem_cons.mp old with current | past
        · subst p
          exact sorted.1 v included
        · exact separated v (List.mem_cons_of_mem h included) p past
      have nextCovered : ∀ v, v ∈ h :: processed ∨ v ∈ rest ++ deferred := by
        intro v
        rcases covered v with old | pending
        · exact Or.inl (List.mem_cons_of_mem h old)
        · rcases List.mem_cons.mp pending with current | remaining
          · exact Or.inl (List.mem_cons.mpr (Or.inl current))
          · exact Or.inr remaining
      have continued : collapseStages I rest next = some before := by
        simpa only [collapseStages, executed] using success
      have result := ih (h :: processed) next sorted.2 nextSeparated nextCovered nextStructure nextEntry continued
      simpa [List.reverse_cons, List.append_assoc] using result

theorem collapse_boundary_entry_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (before : CollapseState V) (head : V) (history rest : List V)
    (split : reversePreorder I = history ++ head :: rest)
    (prefixRun : collapseStages I history initialState = some before) :
    EntryInvariant I history.reverse before := by
  have ordered := reversePreorder_strict I unique
  rw [split] at ordered
  have separated : ∀ h, h ∈ history ++ head :: rest → ∀ p, p ∈ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro _ _ p absent
    exact False.elim (List.not_mem_nil absent)
  have covered : ∀ v, v ∈ ([] : List V) ∨ v ∈ history ++ head :: rest := by
    intro v
    right
    rw [← split]
    exact (reversePreorder_registered I v).mpr (registered v)
  have result := collapseStages_prefix_entry_invariant I registered history (head :: rest) [] initialState before
    ordered separated covered (initial_stage_invariant I.jungle) (initial_entry_invariant I) prefixRun
  simpa using result

/-- The just-processed header remains the representative of its own group. -/
theorem collapseStep_head_owner (I : CollapseInputs V) (state next : CollapseState V) (head : V)
    (root : state.owner head = head) (success : collapseStep I state head = some next) :
    next.owner head = head := by
  by_cases seeded : I.vertices.any (staticSeeds I state head) = true
  · rw [collapseStep, if_pos seeded] at success
    cases collected : collectValidate (staticCollection I state head) with
    | none => simp [collected] at success
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at success
      subst next
      simp [captureBody, root]
  · rw [collapseStep, if_neg seeded] at success
    have same := Option.some.inj success
    subst next
    exact root

/-- One actual state immediately after the header step, with both its prefix
and its suffix executions witnessed. No desired forest facts are premises. -/
theorem collapse_after_boundary (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (finalState : CollapseState V) (head : V) (success : collapse I = some finalState) :
    ∃ history rest before after, reversePreorder I = history ++ head :: rest ∧
      collapseStages I history initialState = some before ∧
      collapseStep I before head = some after ∧ collapseStages I rest after = some finalState := by
  have included := (reversePreorder_registered I head).mpr (registered head)
  obtain ⟨history, rest, before, split, prefixRun, suffixRun⟩ :=
    collapseStages_boundary I (reversePreorder I) initialState finalState head included success
  cases executed : collapseStep I before head with
  | none => simp [collapseStages, executed] at suffixRun
  | some after =>
    have continued : collapseStages I rest after = some finalState := by
      simpa only [collapseStages, executed] using suffixRun
    exact ⟨history, rest, before, after, split, prefixRun, executed, continued⟩

end LNF.Reducible
