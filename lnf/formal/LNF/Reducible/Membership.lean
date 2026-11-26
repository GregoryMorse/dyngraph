module

public import LNF.Reducible.Forest

public section

/-! Exact stored direct bodies and ownership/header-chain correspondence.
The actual program assigns a header only to a previously unassigned group
representative; every existing parent link is preserved by later captures. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u}

structure MemberInvariant (processed : List V) (state : CollapseState V) : Prop where
  roots : ∀ v, state.headers (state.owner v) = none
  chains : ∀ v, Reach (HeaderEdge state.headers) (state.owner v) v
  ownerEdges : ∀ p v, HeaderEdge state.headers p v → state.owner p = state.owner v
  bodies : ∀ h v, v ∈ state.bodies h ↔ state.headers v = some h
  named : ∀ v h, state.headers v = some h → h ∈ processed

theorem initial_member_invariant : MemberInvariant ([] : List V) initialState := by
  refine ⟨fun _ => rfl, fun _ => Reach.refl, ?_, ?_, ?_⟩
  · intro p v impossible
    contradiction
  · intro h v
    simp [initialState]
  · intro v h impossible
    contradiction

variable [DecidableEq V]

omit [DecidableEq V] in
theorem captured_member_unassigned (state : CollapseState V) (body : List V)
    (roots : ∀ v, state.headers (state.owner v) = none)
    (representatives : ∀ v, v ∈ body → state.owner v = v) (v : V) (included : v ∈ body) :
    state.headers v = none := by
  have root := roots v
  rwa [representatives v included] at root

theorem capture_preserves_old_link (state : CollapseState V) (h : V) (body : List V)
    (roots : ∀ v, state.headers (state.owner v) = none)
    (representatives : ∀ v, v ∈ body → state.owner v = v) (p v : V)
    (edge : HeaderEdge state.headers p v) : HeaderEdge (captureBody state h body).headers p v := by
  have outside : v ∉ body := by
    intro included
    have unassigned := captured_member_unassigned state body roots representatives v included
    have impossible : (none : Option V) = some p := unassigned.symm.trans edge
    contradiction
  exact (capture_headers_frame state h body v outside).trans edge

theorem capture_first_parent (state : CollapseState V) (h : V) (body : List V)
    (roots : ∀ v, state.headers (state.owner v) = none)
    (representatives : ∀ v, v ∈ body → state.owner v = v) (v : V) (included : v ∈ body) :
    state.headers v = none ∧ (captureBody state h body).headers v = some h :=
  ⟨captured_member_unassigned state body roots representatives v included,
   capture_header_exact state h body v included⟩

theorem captured_member_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state)
    (members : MemberInvariant processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    {body : List V} (success : collectValidate (staticCollection I state h) = some body) :
    MemberInvariant (h :: processed) (captureBody state h body) := by
  have root := stage_header_root I.jungle processed state structureInv h previous
  have fresh := stage_header_unprocessed I.jungle processed h previous
  have freshOwner := stage_fresh_owner I.jungle processed state structureInv h fresh
  have excluded := static_body_excludes_header I state h registered freshOwner success
  have representatives := fun v included => static_body_representatives I state h registered
    structureInv.partition success (k := v) included
  have preserve := capture_preserves_old_link state h body members.roots representatives
  have chains := fun v => reach_mono preserve (members.chains v)
  have headUnassigned : state.headers h = none := root ▸ members.roots h
  have noHead : ∀ v, state.headers v ≠ some h :=
    fun v link => fresh (members.named v h link)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases captured : state.owner v = h ∨ state.owner v ∈ body
    · change (captureBody state h body).headers
        (if state.owner v = h ∨ state.owner v ∈ body then h else state.owner v) = none
      rw [if_pos captured]
      exact (capture_headers_frame state h body h excluded).trans headUnassigned
    · change (captureBody state h body).headers
        (if state.owner v = h ∨ state.owner v ∈ body then h else state.owner v) = none
      rw [if_neg captured]
      have ownerOutside : state.owner v ∉ body := fun present => captured (Or.inr present)
      exact (capture_headers_frame state h body _ ownerOutside).trans (members.roots v)
  · intro v
    by_cases captured : state.owner v = h ∨ state.owner v ∈ body
    · change Reach (HeaderEdge (captureBody state h body).headers)
        (if state.owner v = h ∨ state.owner v ∈ body then h else state.owner v) v
      rw [if_pos captured]
      rcases captured with atHead | included
      · have chain := chains v
        rwa [atHead] at chain
      · exact reach_trans (reach_edge (capture_header_exact state h body _ included)) (chains v)
    · change Reach (HeaderEdge (captureBody state h body).headers)
        (if state.owner v = h ∨ state.owner v ∈ body then h else state.owner v) v
      rw [if_neg captured]
      exact chains v
  · intro p v edge
    by_cases included : v ∈ body
    · have same := Option.some.inj ((capture_header_exact state h body v included).symm.trans edge)
      subst p
      have ownHead : (captureBody state h body).owner h = h := by simp [captureBody, root]
      have ownVertex : (captureBody state h body).owner v = h := by
        have hit : state.owner v ∈ body := (representatives v included).symm ▸ included
        simp only [captureBody, if_pos (Or.inr hit)]
      exact ownHead.trans ownVertex.symm
    · have oldEdge := (capture_headers_frame state h body v included).symm.trans edge
      have same := members.ownerEdges p v oldEdge
      exact congrArg (fun k => if k = h ∨ k ∈ body then h else k) same
  · intro p v
    by_cases current : p = h
    · subst p
      by_cases included : v ∈ body
      · simp [captureBody, included]
      · simp [captureBody, included, noHead v]
    · by_cases included : v ∈ body
      · have unassigned := captured_member_unassigned state body members.roots representatives v included
        have oldAbsent : v ∉ state.bodies p := by
          intro present
          have oldLink := (members.bodies p v).mp present
          rw [unassigned] at oldLink
          contradiction
        simp [captureBody, current, included, oldAbsent, Ne.symm current]
      · simp only [captureBody, if_neg current, if_neg included]
        exact members.bodies p v
  · intro v p edge
    by_cases included : v ∈ body
    · have same := Option.some.inj ((capture_header_exact state h body v included).symm.trans edge)
      subst p
      exact List.mem_cons_self
    · have oldLink := (capture_headers_frame state h body v included).symm.trans edge
      exact List.mem_cons_of_mem h (members.named v p oldLink)

theorem seedless_member_invariant (I : CollapseInputs V) (processed : List V)
    (state : CollapseState V) (h : V) (members : MemberInvariant processed state) :
    MemberInvariant (h :: processed) (markSeedless I state h) := by
  refine ⟨members.roots, members.chains, members.ownerEdges, members.bodies, ?_⟩
  intro v p edge
  exact List.mem_cons_of_mem h (members.named v p edge)

theorem collapseStep_member_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state next : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (success : collapseStep I state h = some next) : MemberInvariant (h :: processed) next := by
  by_cases seeded : I.vertices.any (staticSeeds I state h) = true
  · rw [collapseStep, if_pos seeded] at success
    cases collected : collectValidate (staticCollection I state h) with
    | none => simp [collected] at success
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at success
      rw [← success]
      exact captured_member_invariant I registered processed state h structureInv members previous collected
  · rw [collapseStep, if_neg seeded] at success
    have same := Option.some.inj success
    rw [← same]
    exact seedless_member_invariant I processed state h members

theorem collapseStep_assigned_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (processed : List V) (state next : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (success : collapseStep I state h = some next) (v p : V) (link : state.headers v = some p) :
    next.headers v = some p := by
  by_cases seeded : I.vertices.any (staticSeeds I state h) = true
  · rw [collapseStep, if_pos seeded] at success
    cases collected : collectValidate (staticCollection I state h) with
    | none => simp [collected] at success
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at success
      rw [← success]
      have representatives := fun w included => static_body_representatives I state h registered
        structureInv.partition collected (k := w) included
      exact capture_preserves_old_link state h body members.roots representatives p v link
  · rw [collapseStep, if_neg seeded] at success
    have same := Option.some.inj success
    rw [← same]
    exact link

theorem collapseStages_member_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (order processed : List V) (state finalState : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed →
      I.jungle.pre (some h) < I.jungle.pre (some p))
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (success : collapseStages I order state = some finalState) :
    MemberInvariant (order.reverse ++ processed) finalState := by
  induction order generalizing processed state with
  | nil =>
    have same : state = finalState := Option.some.inj success
    rw [← same]
    simpa using members
  | cons h rest ih =>
    have sorted := List.pairwise_cons.mp ordered
    have previous := separated h List.mem_cons_self
    cases executed : collapseStep I state h with
    | none => simp [collapseStages, executed] at success
    | some next =>
      have nextStructure := collapseStep_invariant I registered processed state next h structureInv previous executed
      have nextMembers := collapseStep_member_invariant I registered processed state next h structureInv members previous executed
      have nextSeparated : ∀ v, v ∈ rest → ∀ p, p ∈ h :: processed →
          I.jungle.pre (some v) < I.jungle.pre (some p) := by
        intro v inRest p inPast
        rcases List.mem_cons.mp inPast with atHead | old
        · subst p; exact sorted.1 v inRest
        · exact separated v (List.mem_cons_of_mem h inRest) p old
      have nextSuccess : collapseStages I rest next = some finalState := by
        simpa only [collapseStages, executed] using success
      have result := ih (h :: processed) next sorted.2 nextSeparated nextStructure nextMembers nextSuccess
      simpa [List.reverse_cons, List.append_assoc] using result

theorem collapse_member_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state) :
    MemberInvariant (reversePreorder I).reverse state := by
  have separated : ∀ h, h ∈ reversePreorder I → ∀ p, p ∈ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro h _ p absent
    exact False.elim (List.not_mem_nil absent)
  have result := collapseStages_member_invariant I registered (reversePreorder I) [] initialState state
    (reversePreorder_strict I unique) separated (initial_stage_invariant I.jungle) initial_member_invariant success
  simpa using result

theorem collapse_direct_members_exact (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state) (h v : V) :
    v ∈ state.bodies h ↔ state.headers v = some h :=
  (collapse_member_invariant I registered unique success).bodies h v

theorem collapseStages_assigned_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (order processed : List V) (state finalState : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed →
      I.jungle.pre (some h) < I.jungle.pre (some p))
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (success : collapseStages I order state = some finalState)
    (v p : V) (link : state.headers v = some p) : finalState.headers v = some p := by
  induction order generalizing processed state with
  | nil =>
    have same : state = finalState := Option.some.inj success
    rw [← same]
    exact link
  | cons h rest ih =>
    have sorted := List.pairwise_cons.mp ordered
    have previous := separated h List.mem_cons_self
    cases executed : collapseStep I state h with
    | none => simp [collapseStages, executed] at success
    | some next =>
      have nextStructure := collapseStep_invariant I registered processed state next h structureInv previous executed
      have nextMembers := collapseStep_member_invariant I registered processed state next h structureInv members previous executed
      have nextLink := collapseStep_assigned_frame I registered processed state next h structureInv members executed v p link
      have nextSeparated : ∀ w, w ∈ rest → ∀ q, q ∈ h :: processed →
          I.jungle.pre (some w) < I.jungle.pre (some q) := by
        intro w inRest q inPast
        rcases List.mem_cons.mp inPast with atHead | old
        · subst q; exact sorted.1 w inRest
        · exact separated w (List.mem_cons_of_mem h inRest) q old
      have nextSuccess : collapseStages I rest next = some finalState := by
        simpa only [collapseStages, executed] using success
      exact ih (h :: processed) next sorted.2 nextSeparated nextStructure nextMembers nextSuccess nextLink

theorem collapseStages_append (I : CollapseInputs V) (left right : List V) (state : CollapseState V) :
    collapseStages I (left ++ right) state =
      (collapseStages I left state).bind (fun middle => collapseStages I right middle) := by
  induction left generalizing state with
  | nil => rfl
  | cons h rest ih =>
    cases executed : collapseStep I state h <;> simp [collapseStages, executed, ih]

/-- A concrete history and its first assignment event in the actual program. -/
@[expose] def FirstCaptureWitness (I : CollapseInputs V) (order : List V)
    (state finalState : CollapseState V) (v p : V) : Prop :=
  ∃ history rest before body,
    order = history ++ p :: rest ∧
    collapseStages I history state = some before ∧
    before.headers v = none ∧
    I.vertices.any (staticSeeds I before p) = true ∧
    collectValidate (staticCollection I before p) = some body ∧
    v ∈ body ∧
    collapseStages I rest (captureBody before p body) = some finalState

theorem collapseStages_first_capture (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (order processed : List V) (state finalState : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed →
      I.jungle.pre (some h) < I.jungle.pre (some p))
    (structureInv : StageInvariant I.jungle processed state) (members : MemberInvariant processed state)
    (success : collapseStages I order state = some finalState)
    (v p : V) (unassigned : state.headers v = none) (link : finalState.headers v = some p) :
    FirstCaptureWitness I order state finalState v p := by
  induction order generalizing processed state with
  | nil =>
    have same : state = finalState := Option.some.inj success
    rw [← same, unassigned] at link
    contradiction
  | cons h rest ih =>
    have sorted := List.pairwise_cons.mp ordered
    have previous := separated h List.mem_cons_self
    cases executed : collapseStep I state h with
    | none => simp [collapseStages, executed] at success
    | some next =>
      have nextStructure := collapseStep_invariant I registered processed state next h structureInv previous executed
      have nextMembers := collapseStep_member_invariant I registered processed state next h structureInv members previous executed
      have nextSeparated : ∀ w, w ∈ rest → ∀ q, q ∈ h :: processed →
          I.jungle.pre (some w) < I.jungle.pre (some q) := by
        intro w inRest q inPast
        rcases List.mem_cons.mp inPast with atHead | old
        · subst q; exact sorted.1 w inRest
        · exact separated w (List.mem_cons_of_mem h inRest) q old
      have nextSuccess : collapseStages I rest next = some finalState := by
        simpa only [collapseStages, executed] using success
      cases nextHeader : next.headers v with
      | none =>
        obtain ⟨history, suffix, before, body, orderEq, prefixRun, beforeNone, seeded, collected, included, tailRun⟩ :=
          ih (h :: processed) next sorted.2 nextSeparated nextStructure nextMembers nextSuccess nextHeader
        refine ⟨h :: history, suffix, before, body, ?_, ?_, beforeNone, seeded, collected, included, tailRun⟩
        · simp only [List.cons_append, orderEq]
        · simpa only [collapseStages, executed] using prefixRun
      | some q =>
        have stable := collapseStages_assigned_frame I registered rest (h :: processed) next finalState
          sorted.2 nextSeparated nextStructure nextMembers nextSuccess v q nextHeader
        have same := Option.some.inj (stable.symm.trans link)
        subst q
        by_cases seeded : I.vertices.any (staticSeeds I state h) = true
        · have captureRun := executed
          rw [collapseStep, if_pos seeded] at captureRun
          cases collected : collectValidate (staticCollection I state h) with
          | none => simp [collected] at captureRun
          | some body =>
            simp only [collected, Option.map_some, Option.some.injEq] at captureRun
            have included : v ∈ body := by
              by_cases present : v ∈ body
              · exact present
              · have oldValue := capture_headers_frame state h body v present
                rw [captureRun, nextHeader, unassigned] at oldValue
                contradiction
            have parent := capture_header_exact state h body v included
            rw [captureRun, nextHeader] at parent
            have sameParent := Option.some.inj parent
            subst p
            refine ⟨[], rest, state, body, rfl, rfl, unassigned, seeded, collected, included, ?_⟩
            rwa [captureRun]
        · have markRun := executed
          rw [collapseStep, if_neg seeded] at markRun
          have same := Option.some.inj markRun
          have unchanged : next.headers v = none := by rw [← same]; exact unassigned
          rw [nextHeader] at unchanged
          contradiction

theorem collapse_parent_first_capture (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state)
    (v p : V) (link : state.headers v = some p) :
    FirstCaptureWitness I (reversePreorder I) initialState state v p := by
  have separated : ∀ h, h ∈ reversePreorder I → ∀ q, q ∈ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some q) := by
    intro h _ q absent
    exact False.elim (List.not_mem_nil absent)
  exact collapseStages_first_capture I registered (reversePreorder I) [] initialState state
    (reversePreorder_strict I unique) separated (initial_stage_invariant I.jungle)
    initial_member_invariant success v p rfl link

end LNF.Reducible