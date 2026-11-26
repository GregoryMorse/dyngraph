module

public import LNF.Reducible.DeletionFinalClosure
import LNF.Reducible.DeletionSweepGroups

public section

/-! Actual normal deletion accounts for every original direct child of
computed common h. Current-natural survivors are captured by the completed
first sweep; all other original children follow the proved release closure.
No complete visited set is provided by the caller. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Static entry/back closure suffices for first-sweep capture of every
current-natural original direct child; exact inner-family soundness is not
an extra premise for this completeness direction. -/
theorem executeSourceDeletionNormal_natural_headed_body (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (entries : FamilyEntries I headers) (backs : SaturatedBackMembers I headers)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining)) :
    let ascent := executeSourceDeletionAscent I registered head headers remaining proper guarded
    ∀ key, headers key = some head → NaturalMembers I head key → key ∈ ascent.state.body := by
  dsimp only
  let strict := deletionAscent_initial_strict I.jungle headers proper
  let query := fun source => findLoopHead I.jungle headers strict source head
  let initial := initializeDeletionSweep I query head head headers [] remaining
  have shape := initializeDeletionAscent_shape I query head headers remaining proper guarded
  obtain ⟨iterations, pops, trace, run, release, _, _⟩ :=
    executeSourceDeletionNormal_runs I registered head headers remaining proper guarded notStop
  obtain ⟨first, n, firstRun, empty, included, _⟩ :=
    deletionAscentRun_first_sweep_preserved shape notStop run
  intro key headed natural
  have covered := deletionInitialSweepClosure_covers_natural I registered query head headers strict
    entries backs (fun _ => rfl) remaining natural
  have captured := deletionSweepRun_closure_complete shape.sweep.fresh firstRun empty covered
  have same : query key = key := findLoopHead_equal_parent_stops I.jungle headers strict key head headed
  rw [same] at captured
  exact included key captured

/-- ALL original-h children are in the actual capture/release trace.
This combines the independently derived survivor and lost-member closures,
and carries final predecessor-family closure and global current soundness. -/
theorem executeSourceDeletionNormal_common_all_children (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (remaining : List V) (pending : remaining = [findLoopHead I.jungle state.headers strict source head])
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let query := fun v => findLoopHead I.jungle state.headers strict v head
    let initial := initializeDeletionSweep current query head head state.headers [] remaining
    let ascent := executeSourceDeletionAscent current registered head state.headers remaining proper guarded
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    ∃ iterations pops trace, DeletionAscentRun current query head head initial ascent iterations pops ∧
      DeletionReleaseRun current query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧
      final.queue = [] ∧ pops + trace.length ≤ I.vertices.length ∧
      (∀ key, state.headers key = some head → key ∈ ascent.state.body ++ trace) ∧
      DeletionFinalPredClosed current query head state.headers (ascent.state.body ++ trace) final.headers ∧
      (∀ outer vertex, TransitiveMembers final.headers outer vertex → NaturalMembers current outer vertex) := by
  dsimp only
  let current := withBackEdge I source target false
  let proper := (collapse_stage_invariant I registered unique success).links
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  let initial := initializeDeletionSweep current query head head state.headers [] remaining
  let ascent := executeSourceDeletionAscent current registered head state.headers remaining proper guarded
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head state.headers remaining proper guarded
  obtain ⟨iterations, pops, trace, run, release, empty, bound, lost, links, families⟩ :=
    executeSourceDeletionNormal_common_sound I valid registered unique success strict source target head found outside notTree remaining pending guarded notStop
  obtain ⟨entries, backs⟩ := fixedDeletion_entries_back I valid registered unique success source target
  have survivors := executeSourceDeletionNormal_natural_headed_body current registered head state.headers remaining
    proper guarded entries backs notStop
  have different : ascent.destination ≠ some head := fun same =>
    notStop ((deletionAscentRun_same_head_iff (I := current) shape run).mp same)
  refine ⟨iterations, pops, trace, run, release, empty, bound, ?_,
    deletionAscentReleaseRun_final_pred_closed (I := current) shape run rfl different release empty, families⟩
  intro key headed
  by_cases natural : NaturalMembers current head key
  · exact List.mem_append.mpr (Or.inl (survivors key headed natural))
  · exact lost key headed natural

omit [DecidableEq V] in
/-- Monotone shrinking of a strict forest cannot leave a transitive h
membership at an original direct child while changing that child's parent. -/
theorem header_members_original_child_iff (J : Jungle V) (original updated : V → Option V)
    (strict : StrictHeaders J original)
    (shrinks : ∀ outer vertex, TransitiveMembers updated outer vertex → TransitiveMembers original outer vertex)
    {head vertex : V} (headed : original vertex = some head) :
    TransitiveMembers updated head vertex ↔ updated vertex = some head := by
  constructor
  · intro member
    cases member with
    | direct link => exact link
    | @inner parent vertex prior last =>
        have upper := shrinks head parent prior
        have parentMember := shrinks parent vertex (TransitiveMembers.direct last)
        cases parentMember with
        | direct oldLast =>
            have same : parent = head := Option.some.inj (oldLast.symm.trans headed)
            subst parent
            have rank := transitive_members_strict J original (fun p v link => strict v p link) upper
            omega
        | @inner middle vertex path oldLast =>
            have same : middle = head := Option.some.inj (oldLast.symm.trans headed)
            subst middle
            have forward := transitive_members_strict J original (fun p v link => strict v p link) upper
            have backward := transitive_members_strict J original (fun p v link => strict v p link) path
            omega
  · exact TransitiveMembers.direct

/-- For every original-h child, the actual normal program retains the
immediate header h exactly for its current-natural survivors, also at
non-root common headers. -/
theorem executeSourceDeletionNormal_common_child_head_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (remaining : List V) (pending : remaining = [findLoopHead I.jungle state.headers strict source head])
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    ∀ key, state.headers key = some head →
      (final.headers key = some head ↔ NaturalMembers current head key) := by
  dsimp only
  let current := withBackEdge I source target false
  let proper := (collapse_stage_invariant I registered unique success).links
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  have shape := initializeDeletionAscent_shape current query head state.headers remaining proper guarded
  obtain ⟨iterations, pops, trace, run, release, _⟩ :=
    executeSourceDeletionNormal_runs current registered head state.headers remaining proper guarded notStop
  have shrinks := deletionAscentReleaseRun_members_old (I := current) shape run release
  have exactFamily := executeSourceDeletionNormal_common_family_exact I valid registered unique success strict
    source target head found outside notTree remaining pending guarded notStop
  intro key headed
  exact (header_members_original_child_iff I.jungle state.headers _ strict shrinks headed).symm.trans (exactFamily key)

end LNF.Reducible
