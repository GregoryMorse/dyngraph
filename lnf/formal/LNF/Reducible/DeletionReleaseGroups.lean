module

public import LNF.Reducible.DeletionDispatchGroups
public import LNF.Reducible.DeletionAscentRelease
import LNF.Reducible.DeletionSweepGroups

public section

/-! Current graph meaning of the first-sweep residual release closure for
non-tree deletion. Whole proper inner families are derived from the old
execution and the computed NCA. Actual sweep history supplies body and
pending identities; no correct current group or final forest is an input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Non-forward caller geometry excludes the formerly unresolved h=x case
in the fixed-jungle computed common-header branch. -/
theorem nearestCommonHeader_not_source_of_outside (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (proper : ∀ key parent, headers key = some parent → J.Anc parent key)
    (source target head : V) (outside : ¬ J.Anc source target)
    (found : nearestCommonHeader J headers strict source target = some head) : head ≠ source := by
  intro same
  have geometry := (nearestCommonHeader_geometry J headers strict proper source target head found).2
  rw [same] at geometry
  exact outside geometry

theorem nearestCommonHeader_guard_of_outside (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (proper : ∀ key parent, headers key = some parent → J.Anc parent key)
    (source target head : V) (outside : ¬ J.Anc source target)
    (found : nearestCommonHeader J headers strict source target = some head) :
    headers (findLoopHead J headers strict source head) = some head :=
  (nearestCommonHeader_pending_guard J headers strict source target head found).resolve_left
    (nearestCommonHeader_not_source_of_outside J headers strict proper source target head outside found)

/-- Every actual non-forward selection branch uses the same frozen source
representative. The raw direct-back-parent case is proved equal to it. -/
theorem chooseDeletionHeader_pending_eq_source_rep (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (proper : ∀ key parent, headers key = some parent → J.Anc parent key)
    (source target : V) (backCross : Bool) (outside : ¬ J.Anc source target)
    (head : V) (remaining : List V)
    (selected : chooseDeletionHeader J headers strict source target backCross = some (head, remaining)) :
    remaining = [findLoopHead J headers strict source head] := by
  by_cases cross : backCross = true
  · cases outcome : firstAncestorHeader J headers strict source target with
    | none => simp [chooseDeletionHeader, cross, outcome] at selected
    | some chosen =>
        have pair : (chosen, [findLoopHead J headers strict source chosen]) = (head, remaining) := by
          apply Option.some.inj
          simpa [chooseDeletionHeader, cross, outcome] using selected
        have same : chosen = head := congrArg Prod.fst pair
        have pending : [findLoopHead J headers strict source chosen] = remaining := congrArg Prod.snd pair
        simpa only [same] using pending.symm
  · by_cases sourceParent : headers source = some target
    · have pair : (target, [source]) = (head, remaining) := by
        apply Option.some.inj
        simpa [chooseDeletionHeader, cross, sourceParent] using selected
      have same : target = head := congrArg Prod.fst pair
      have pending : [source] = remaining := congrArg Prod.snd pair
      rw [← same, findLoopHead_equal_parent_stops J headers strict source target sourceParent]
      exact pending.symm
    · have notTarget : headers target ≠ some source := fun link => outside (proper target source link)
      cases outcome : nearestCommonHeader J headers strict source target with
      | none => simp [chooseDeletionHeader, cross, sourceParent, notTarget, outcome] at selected
      | some chosen =>
          have pair : (chosen, [findLoopHead J headers strict source chosen]) = (head, remaining) := by
            apply Option.some.inj
            simpa [chooseDeletionHeader, cross, sourceParent, notTarget, outcome] using selected
          have same : chosen = head := congrArg Prod.fst pair
          have pending : [findLoopHead J headers strict source chosen] = remaining := congrArg Prod.snd pair
          simpa only [same] using pending.symm

/-- Derive the complete selected-pending guard from the ACTUAL selector on
an old accepted edge and primitive non-forward/back-cross geometry. -/
theorem chooseDeletionHeader_pending_guard_of_outside (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (head : V) (remaining : List V)
    (selected : chooseDeletionHeader I.jungle state.headers strict source target backCross = some (head, remaining)) :
    ∀ key, key ∈ remaining → state.headers key = some head := by
  have projection := chooseDeletionHeader_head_common I valid registered unique success strict source target backCross edge crossGeometry
  rw [selected] at projection
  have found : nearestCommonHeader I.jungle state.headers strict source target = some head := projection.symm
  have proper := (collapse_stage_invariant I registered unique success).links
  have pending := chooseDeletionHeader_pending_eq_source_rep I.jungle state.headers strict
    (fun key parent link => (proper key parent link).1) source target backCross outside head remaining selected
  intro key present
  rw [pending] at present
  have same := List.mem_singleton.mp present
  subst key
  exact nearestCommonHeader_guard_of_outside I.jungle state.headers strict
    (fun key parent link => (proper key parent link).1) source target head outside found

/-- A whole old h-member is current-natural at h exactly when its frozen
direct representative is. Correct proper inner families are derived from
computed NCA and old execution, not passed in as an oracle contract. -/
theorem common_header_member_query_natural_iff (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (notTree : ¬ I.jungle.realTreeEdge source target) {v : V}
    (member : TransitiveMembers state.headers head v) :
    NaturalMembers (withBackEdge I source target false) head v ↔
      NaturalMembers (withBackEdge I source target false) head (findLoopHead I.jungle state.headers strict v head) := by
  let current := withBackEdge I source target false
  let key := findLoopHead I.jungle state.headers strict v head
  have proper := (collapse_stage_invariant I registered unique success).links
  have headed : state.headers key = some head := findLoopHead_member_parent I.jungle state.headers strict head member
  have geometry := proper key head headed
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  constructor
  · intro natural
    obtain ⟨n, run, _⟩ := findLoopHead_run I.jungle state.headers strict v head
    have below : I.jungle.Anc key v := climbRun_subtree (fun a b link => (proper a b link).1) run
    exact natural_members_tree_ancestor current currentValid geometry.1 (Ne.symm geometry.2) below natural
  · intro keyNatural
    rcases findLoopHead_owns_source I.jungle state.headers strict v head with same | group
    · simpa only [same] using keyNatural
    · have currentGroup := (common_header_inner_members_exact I valid registered unique success strict source target head found
        (TransitiveMembers.direct headed) v).mp group
      exact natural_members_nested current keyNatural currentGroup

/-- Actual completed first sweep followed by literal release has exactly
the direct h-representatives with no surviving current return. The proof
follows the first deleted-edge prefix backward through real family entries
and back-source saturation, and uses the ACTUAL swept body/pending set. -/
theorem common_header_first_release_closure_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    {swept : DeletionSweepState V} {n : Nat}
    (run : DeletionSweepRun (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head
      (initializeDeletionSweep (withBackEdge I source target false)
        (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers []
        [findLoopHead I.jungle state.headers strict source head]) swept n)
    (empty : swept.queue = []) (key : V) :
    DeletionReleaseClosure (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head swept.body (deletionReleaseStateOfSweep swept) key ↔
      state.headers key = some head ∧ ¬ NaturalMembers (withBackEdge I source target false) head key := by
  let current := withBackEdge I source target false
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  let releaseInitial := deletionReleaseStateOfSweep swept
  let C := DeletionReleaseClosure current query head swept.body releaseInitial
  have proper := (collapse_stage_invariant I registered unique success).links
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  have boundary := fixedDeletion_entries_back I valid registered unique success source target
  have sourceHeaded : state.headers (query source) = some head :=
    nearestCommonHeader_guard_of_outside I.jungle state.headers strict (fun key parent link => (proper key parent link).1) source target head outside found
  have initialShape := initializeDeletionSweep_shape current query head head state.headers [] [query source] proper (by simp)
  have pendingGuard : ∀ key, key ∈ [query source] → state.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact sourceHeaded
  have headers := deletionInitialSweepRun_headers_frame current query head state.headers [query source] initialShape run empty
  have bodyExact := deletionInitialSweepRun_body_exact current currentValid registered query head state.headers proper strict
    boundary.1 boundary.2 (fun _ => rfl) [query source] run empty
  have pendingExact := deletionInitialSweepRun_remaining_exact current currentValid registered query head state.headers proper strict
    boundary.1 boundary.2 (fun _ => rfl) [query source] pendingGuard run empty
  have currentSubset : ∀ a b, current.edge a b = true → I.edge a b = true := withEdge_remove_mono I source target
  have groupNatural : ∀ {v}, TransitiveMembers state.headers head v →
      (NaturalMembers current head v ↔ NaturalMembers current head (query v)) := by
    intro v member
    exact common_header_member_query_natural_iff I valid registered unique success strict source target head found notTree member
  constructor
  · intro released
    apply closure_least (P := fun key => state.headers key = some head ∧ ¬ NaturalMembers current head key) ?_ ?_ released
    · intro key pending
      have kept := (pendingExact key).mp pending
      exact ⟨pendingGuard key kept.1, kept.2⟩
    · intro candidate target expansion captured
      obtain ⟨fresh, guarded, raw, _, edge, _, _, lifted⟩ := (deletionSweepPredKeys_mem current query head head
        releaseInitial.headers swept.body target candidate).mp expansion
      have headed : state.headers candidate = some head := by
        have guard := guarded.elim id id
        change swept.headers candidate = some head at guard
        rw [headers] at guard
        exact guard
      exact ⟨headed, fun natural => fresh ((bodyExact candidate).mpr ⟨headed, natural⟩)⟩
  · rintro ⟨headed, lost⟩
    have oldNatural := collapse_members_return I valid registered unique success (TransitiveMembers.direct headed)
    have first := deletion_inside_return_first_cases I current source target
      (by intro a b; rfl) (I.jungle.Anc head) oldNatural.2.2
    have propagate : ∀ {a b}, Reach (inside (fun a b => current.edge a b = true) (I.jungle.Anc head)) a b →
        Reach (inside (fun a b => current.edge a b = true) (I.jungle.Anc head)) key a →
        Reach (inside (fun a b => I.edge a b = true) (I.jungle.Anc head)) b head → C (query b) → C (query a) := by
      intro a b walk
      induction walk with
      | refl => exact fun _ _ covered => covered
      | @tail raw next history step ih =>
          intro beforeStart suffix covered
          have before := reach_trans beforeStart history
          have through := reach_trans before (reach_edge step)
          have rawNotHead : raw ≠ head := by
            intro same
            subst raw
            exact lost ⟨oldNatural.1, oldNatural.2.1, before⟩
          have nextNotHead : next ≠ head := by
            intro same
            subst next
            exact lost ⟨oldNatural.1, oldNatural.2.1, through⟩
          have rawLost : ¬ NaturalMembers current head raw :=
            fun natural => lost ⟨oldNatural.1, oldNatural.2.1, reach_trans before natural.2.2⟩
          have oldReturn := reach_trans (reach_edge ⟨step.1, step.2.1, currentSubset _ _ step.2.2⟩) suffix
          have rawOld : NaturalMembers I head raw := ⟨rawNotHead, step.1, oldReturn⟩
          have nextOld : NaturalMembers I head next := ⟨nextNotHead, step.2.1, suffix⟩
          have rawMember := natural_members_captured I registered unique success rawOld
          have nextMember := natural_members_captured I registered unique success nextOld
          have rawHeaded : state.headers (query raw) = some head := findLoopHead_member_parent I.jungle state.headers strict head rawMember
          have nextHeaded : state.headers (query next) = some head := findLoopHead_member_parent I.jungle state.headers strict head nextMember
          have fresh : query raw ∉ swept.body := by
            intro captured
            have natural := (bodyExact (query raw)).mp captured |>.2
            exact rawLost ((groupNatural rawMember).mpr natural)
          apply ih beforeStart oldReturn
          by_cases representative : next = query next
          · have nextCovered : C next := representative ▸ covered
            have nextParent : state.headers next = some head := representative ▸ nextHeaded
            by_cases self : raw = next
            · subst raw
              exact covered
            · by_cases back : staticBack current raw next = true
              · have member := boundary.2 raw next step.2.2 back
                have same : query raw = next := findLoopHead_direct_group I.jungle state.headers strict head next nextParent (Or.inr member)
                rw [same]
                exact nextCovered
              · have nonback : staticBack current raw next = false := by
                  cases value : staticBack current raw next with
                  | false => rfl
                  | true => exact False.elim (back value)
                have releaseHeaded : releaseInitial.headers (query raw) = some head := by
                  change swept.headers (query raw) = some head
                  rw [headers]
                  exact rawHeaded
                exact PredClosure.pred ((deletionSweepPredKeys_mem current query head head releaseInitial.headers swept.body next (query raw)).mpr
                  ⟨fresh, Or.inl releaseHeaded, raw, registered raw, step.2.2, self, nonback, rfl⟩) nextCovered
          · have owned := findLoopHead_owns_source I.jungle state.headers strict next head
            have member := owned.resolve_left (Ne.symm representative)
            have rawGroup : raw = query next ∨ TransitiveMembers state.headers (query next) raw := by
              by_cases same : raw = query next
              · exact Or.inl same
              · exact Or.inr (boundary.1 (query next) raw next step.2.2 same member)
            have same : query raw = query next := findLoopHead_direct_group I.jungle state.headers strict head (query next) nextHeaded rawGroup
            rw [same]
            exact covered
    rcases first with survives | ⟨before, deleted, after⟩
    · exact False.elim (lost ⟨oldNatural.1, oldNatural.2.1, survives⟩)
    · have sourceNotHead : source ≠ head := by
        intro same
        subst source
        exact lost ⟨oldNatural.1, oldNatural.2.1, before⟩
      have sourceOld : NaturalMembers I head source := ⟨sourceNotHead, deleted.1, reach_trans (reach_edge deleted) after⟩
      have sourceMember := natural_members_captured I registered unique success sourceOld
      have sourceLost : ¬ NaturalMembers current head source :=
        fun natural => lost ⟨oldNatural.1, oldNatural.2.1, reach_trans before natural.2.2⟩
      have representativeLost : ¬ NaturalMembers current head (query source) :=
        fun natural => sourceLost ((groupNatural sourceMember).mpr natural)
      have sourceSeed : query source ∈ releaseInitial.queue :=
        (pendingExact (query source)).mpr ⟨List.mem_singleton.mpr rfl, representativeLost⟩
      have captured := propagate before Reach.refl (reach_trans (reach_edge deleted) after) (PredClosure.seed sourceSeed)
      have same : query key = key := findLoopHead_equal_parent_stops I.jungle state.headers strict key head headed
      simpa only [same] using captured

end LNF.Reducible
