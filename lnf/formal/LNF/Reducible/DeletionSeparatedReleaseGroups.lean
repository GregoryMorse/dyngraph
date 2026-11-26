module

public import LNF.Reducible.DeletionSeparatedCommon
import LNF.Reducible.DeletionSweepGroups

public section

/-! Actual first-sweep/release coverage and full normal soundness for separated
endpoints, independently of their DFS interval order. Primitive current
ancestry replaces the earlier literal interval-gap premise; every repair,
frozen query, sweep, release and return remains the actual source object.
The original audited development is unchanged. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- All committed prefix direct links whose parent is not the selected common header are already current-natural. -/
theorem deletion_rehangRepair_separated_common_nonhead_link_natural (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    {parent vertex : V} (link : (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers vertex = some parent)
    (different : parent ≠ head) : NaturalMembers current parent vertex := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  apply Classical.byContradiction
  intro notNatural
  have extra : ¬ TransitiveMembers oracle.headers parent vertex :=
    fun member => notNatural (collapse_members_return current valid registered unique oracleRun member)
  have covered := deletion_rehangRepair_extra_separated_common_member old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found separated oracleRun (TransitiveMembers.direct link) extra
  have nested : TransitiveMembers committed.headers head parent := by
    cases covered with
    | direct directLink => exact False.elim (different (Option.some.inj (link.symm.trans directLink)))
    | @inner between vertex prior last =>
      have same : parent = between := Option.some.inj (link.symm.trans last)
      subst parent
      exact prior
  have later := transitive_members_strict current.jungle committed.headers (fun p v link => geometry.2 v p link) nested
  have currentMember := (deletion_rehangRepair_below_common_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found oracleRun parent vertex later).mp
    (TransitiveMembers.direct link)
  exact notNatural (collapse_members_return current valid registered unique oracleRun currentMember)

/-- The selected header retains a genuine current return to every prefix containing header. -/
theorem deletion_rehangRepair_separated_common_enclosing_anchor_natural (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    {outer : V} (nested : TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers outer head) :
    NaturalMembers current outer head := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  apply Classical.byContradiction
  intro notNatural
  have extra : ¬ TransitiveMembers oracle.headers outer head :=
    fun member => notNatural (collapse_members_return current valid registered unique oracleRun member)
  have self := deletion_rehangRepair_extra_separated_common_member old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found separated oracleRun nested extra
  have rank := transitive_members_strict current.jungle committed.headers (fun p v link => geometry.2 v p link) self
  omega

/-- The ACTUAL completed first-sweep release closure is exactly the currently stale direct children of the computed common header. -/
theorem deletion_rehangRepair_separated_common_first_release_closure_exact (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    {swept : DeletionSweepState V} {n : Nat}
    (run : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      DeletionSweepRun current query head head
        (initializeDeletionSweep current query head head committed.headers [] [query source]) swept n)
    (empty : swept.queue = []) (key : V) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
    let query := fun v => findLoopHead current.jungle committed.headers strict v head
    DeletionReleaseClosure current query head swept.body (deletionReleaseStateOfSweep swept) key ↔
      committed.headers key = some head ∧ ¬ NaturalMembers current head key := by
  dsimp only at run ⊢
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  let releaseInitial := deletionReleaseStateOfSweep swept
  let C := DeletionReleaseClosure current query head swept.body releaseInitial
  have boundary : FamilyEntries current committed.headers ∧ SaturatedBackMembers current committed.headers := by
    rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents success (fun h => current.edge h h)]
    exact deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success
  have chosen := nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head separated found
  have sourceMember := chosen.2.2.1
  have sourceHeaded : committed.headers (query source) = some head := chosen.2.2.2.2
  have initialShape := initializeDeletionSweep_shape current query head head committed.headers [] [query source] geometry.1 (by simp)
  have pendingGuard : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact sourceHeaded
  have headers := deletionInitialSweepRun_headers_frame current query head committed.headers [query source] initialShape run empty
  have bodyExact := deletionInitialSweepRun_body_exact current valid registered query head committed.headers geometry.1 geometry.2
    boundary.1 boundary.2 (fun _ => rfl) [query source] run empty
  have pendingExact := deletionInitialSweepRun_remaining_exact current valid registered query head committed.headers geometry.1 geometry.2
    boundary.1 boundary.2 (fun _ => rfl) [query source] pendingGuard run empty
  have groupNatural : ∀ {v}, TransitiveMembers committed.headers head v →
      (NaturalMembers current head v ↔ NaturalMembers current head (query v)) := by
    intro v member
    exact (deletion_rehangRepair_common_member_query_natural_iff old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found oracleRun v member).symm
  constructor
  · intro released
    apply closure_least (P := fun key => committed.headers key = some head ∧ ¬ NaturalMembers current head key) ?_ ?_ released
    · intro key pending
      have kept := (pendingExact key).mp pending
      exact ⟨pendingGuard key kept.1, kept.2⟩
    · intro candidate target expansion captured
      obtain ⟨fresh, guarded, raw, _, edge, _, _, lifted⟩ := (deletionSweepPredKeys_mem current query head head
        releaseInitial.headers swept.body target candidate).mp expansion
      have headed : committed.headers candidate = some head := by
        have guard := guarded.elim id id
        change swept.headers candidate = some head at guard
        rw [headers] at guard
        exact guard
      exact ⟨headed, fun natural => fresh ((bodyExact candidate).mpr ⟨headed, natural⟩)⟩
  · rintro ⟨headed, lost⟩
    have oldNatural := deletion_rehangRepair_member_old_return old current oldValid valid oldRegistered oldUnique registered
      state oldInvariant.1 moved region parents (single_deletion_edge_subset old current source target single) success
      (fun h => current.edge h h) (TransitiveMembers.direct headed)
    have extra : ¬ TransitiveMembers oracle.headers head key :=
      fun member => lost (collapse_members_return current valid registered unique oracleRun member)
    have before := (deletion_rehangRepair_extra_current_boundaries old current oldValid valid oldRegistered oldUnique registered unique
      state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) oracleRun
      (TransitiveMembers.direct headed) extra).1.1
    have propagate : ∀ {a b}, Reach (inside (fun a b => current.edge a b = true) (current.jungle.Anc head)) a b →
        Reach (inside (fun a b => current.edge a b = true) (current.jungle.Anc head)) key a →
        Reach (inside (fun a b => current.edge a b = true) (current.jungle.Anc head)) b source → C (query b) → C (query a) := by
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
          have rawSuffix := reach_trans (reach_edge step) suffix
          have rawMember : TransitiveMembers committed.headers head raw := by
            rcases family_entries_inside_reach_cases current committed.headers boundary.1 head (current.jungle.Anc head)
              rawSuffix sourceMember with member | returned
            · exact member
            · exact False.elim (lost ⟨oldNatural.1, oldNatural.2.1, reach_trans before returned⟩)
          have nextMember : TransitiveMembers committed.headers head next := by
            rcases family_entries_inside_reach_cases current committed.headers boundary.1 head (current.jungle.Anc head)
              suffix sourceMember with member | returned
            · exact member
            · exact False.elim (lost ⟨oldNatural.1, oldNatural.2.1, reach_trans through returned⟩)
          have rawHeaded : committed.headers (query raw) = some head := findLoopHead_member_parent current.jungle committed.headers geometry.2 head rawMember
          have nextHeaded : committed.headers (query next) = some head := findLoopHead_member_parent current.jungle committed.headers geometry.2 head nextMember
          have fresh : query raw ∉ swept.body := by
            intro captured
            have natural := (bodyExact (query raw)).mp captured |>.2
            exact rawLost ((groupNatural rawMember).mpr natural)
          apply ih beforeStart rawSuffix
          by_cases representative : next = query next
          · have nextCovered : C next := representative ▸ covered
            have nextParent : committed.headers next = some head := representative ▸ nextHeaded
            by_cases self : raw = next
            · subst raw
              exact covered
            · by_cases back : staticBack current raw next = true
              · have member := boundary.2 raw next step.2.2 back
                have same : query raw = next := findLoopHead_direct_group current.jungle committed.headers geometry.2 head next nextParent (Or.inr member)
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
          · have owned := findLoopHead_owns_source current.jungle committed.headers geometry.2 next head
            have member := owned.resolve_left (Ne.symm representative)
            have rawGroup : raw = query next ∨ TransitiveMembers committed.headers (query next) raw := by
              by_cases same : raw = query next
              · exact Or.inl same
              · exact Or.inr (boundary.1 (query next) raw next step.2.2 same member)
            have same : query raw = query next := findLoopHead_direct_group current.jungle committed.headers geometry.2 head (query next) nextHeaded rawGroup
            rw [same]
            exact covered
    have sourceLost : ¬ NaturalMembers current head source :=
      fun natural => lost ⟨oldNatural.1, oldNatural.2.1, reach_trans before natural.2.2⟩
    have representativeLost : ¬ NaturalMembers current head (query source) :=
      fun natural => sourceLost ((groupNatural sourceMember).mpr natural)
    have sourceSeed : query source ∈ releaseInitial.queue :=
      (pendingExact (query source)).mpr ⟨List.mem_singleton.mpr rfl, representativeLost⟩
    have captured := propagate before Reach.refl Reach.refl (PredClosure.seed sourceSeed)
    have same : query key = key := findLoopHead_equal_parent_stops current.jungle committed.headers geometry.2 key head headed
    simpa only [same] using captured


/-- Every actual stale original direct child is visited by the total corrected normal ascent/release, with completed registry-bounded traces. -/
theorem deletion_rehangRepair_separated_common_normal_stale_children_covered (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source])) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.2
    let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
    let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
    let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
    ∃ iterations pops trace, DeletionAscentRun current query head head initial ascent iterations pops ∧
      DeletionReleaseRun current query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧
      final.queue = [] ∧ pops + trace.length ≤ current.vertices.length ∧
      (∀ key, committed.headers key = some head → ¬ NaturalMembers current head key → key ∈ ascent.state.body ++ trace) := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.2
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
  let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  obtain ⟨iterations, pops, trace, run, release, empty, iterationsBound, popsBound, uniqueTrace, frozen⟩ :=
    executeSourceDeletionNormal_runs current registered head committed.headers [query source] geometry.1 guarded notStop
  have different : ascent.destination ≠ some head := fun same =>
    notStop ((deletionAscentRun_same_head_iff (I := current) shape run).mp same)
  obtain ⟨firstPops, firstRun, firstEmpty⟩ :=
    executeDeletionSweep_run current registered query head head (ancestor_refl current.jungle head) initial shape.sweep
  refine ⟨iterations, pops, trace, run, release, empty, popsBound, ?_⟩
  intro key headed lost
  have stale := (deletion_rehangRepair_separated_common_first_release_closure_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found separated firstRun firstEmpty key).mpr ⟨headed, lost⟩
  exact deletionAscentReleaseRun_prior_closure_covered (I := current) shape rfl firstRun run different release empty key stale


/-- Every final direct link and every transitive family of the ACTUAL corrected normal executor has a genuine current return. No desired final forest or absent-stale-child premise is supplied. -/
theorem deletion_rehangRepair_separated_common_normal_all_members_natural (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source])) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.2
    let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
    let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
    let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
    ∃ iterations pops trace, DeletionAscentRun current query head head initial ascent iterations pops ∧
      DeletionReleaseRun current query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧
      final.queue = [] ∧ pops + trace.length ≤ current.vertices.length ∧
      (∀ key, committed.headers key = some head → ¬ NaturalMembers current head key → key ∈ ascent.state.body ++ trace) ∧
      (∀ vertex parent, final.headers vertex = some parent → NaturalMembers current parent vertex) ∧
      (∀ outer vertex, TransitiveMembers final.headers outer vertex → NaturalMembers current outer vertex) := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.2
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
  let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  obtain ⟨iterations, pops, trace, run, release, empty, bound, returned⟩ :=
    executeSourceDeletionNormal_returns current valid registered head committed.headers [query source] geometry.1 guarded notStop
  have different : ascent.destination ≠ some head := fun same =>
    notStop ((deletionAscentRun_same_head_iff (I := current) shape run).mp same)
  obtain ⟨firstPops, firstRun, firstEmpty⟩ :=
    executeDeletionSweep_run current registered query head head (ancestor_refl current.jungle head) initial shape.sweep
  have coverage : ∀ key, committed.headers key = some head → ¬ NaturalMembers current head key → key ∈ ascent.state.body ++ trace := by
    intro key headed lost
    have stale := (deletion_rehangRepair_separated_common_first_release_closure_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found separated firstRun firstEmpty key).mpr ⟨headed, lost⟩
    exact deletionAscentReleaseRun_prior_closure_covered (I := current) shape rfl firstRun run different release empty key stale
  have linksNatural : ∀ vertex parent, final.headers vertex = some parent → NaturalMembers current parent vertex := by
    intro vertex parent link
    by_cases oldHeaded : committed.headers vertex = some head
    · by_cases visited : vertex ∈ ascent.state.body ++ trace
      · exact returned vertex visited parent link
      · have frame := deletionAscentReleaseRun_unvisited_header_frame (I := current) run release vertex visited
        have same : parent = head := Option.some.inj (link.symm.trans (frame.trans oldHeaded))
        subst parent
        by_cases natural : NaturalMembers current head vertex
        · exact natural
        · exact False.elim (visited (coverage vertex oldHeaded natural))
    · have frame := deletionAscentReleaseRun_nonhead_header_frame (I := current) shape run release vertex oldHeaded
      have oldLink : committed.headers vertex = some parent := frame.symm.trans link
      have notHead : parent ≠ head := fun same => oldHeaded (by simpa only [same] using oldLink)
      exact deletion_rehangRepair_separated_common_nonhead_link_natural old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found separated oldLink notHead
  refine ⟨iterations, pops, trace, run, release, empty, bound, coverage, linksNatural, ?_⟩
  intro outer vertex member
  induction member with
  | direct link => exact linksNatural _ _ link
  | @inner between vertex prior last ih => exact natural_members_nested current ih (linksNatural vertex between last)

/-- Every visited/released original selected-header child carries every inherited member in its original current-exact child family to its actual final nonempty parent. -/
theorem deletion_rehangRepair_separated_common_normal_original_groups_return (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source])) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.2
    let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
    let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
    let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
    ∃ iterations pops trace, DeletionAscentRun current query head head initial ascent iterations pops ∧
      DeletionReleaseRun current query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧
      final.queue = [] ∧ pops + trace.length ≤ current.vertices.length ∧
      (∀ key, key ∈ ascent.state.body ++ trace → committed.headers key = some head →
        ∀ parent, final.headers key = some parent →
        ∀ vertex, vertex = key ∨ TransitiveMembers committed.headers key vertex → NaturalMembers current parent vertex) := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.2
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
  let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  obtain ⟨iterations, pops, trace, run, release, empty, bound, returned⟩ :=
    executeSourceDeletionNormal_returns current valid registered head committed.headers [query source] geometry.1 guarded notStop
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  refine ⟨iterations, pops, trace, run, release, empty, bound, ?_⟩
  intro key captured headed parent link vertex inherited
  have keyNatural := returned key captured parent link
  rcases inherited with same | member
  · subst vertex
    exact keyNatural
  · have later := geometry.2 key head headed
    have currentMember := (deletion_rehangRepair_below_common_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found oracleRun key vertex later).mp member
    exact natural_members_nested current keyNatural (collapse_members_return current valid registered unique oracleRun currentMember)


/-- All genuine current members of the computed common header survive the ACTUAL normal ascent/release, including inherited groups. Combined with full final soundness, its entire final family is exact. -/
theorem deletion_rehangRepair_separated_common_normal_family_exact (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source])) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.2
    let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
    ∀ vertex, TransitiveMembers final.headers head vertex ↔ NaturalMembers current head vertex := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.2
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
  let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  obtain ⟨iterations, pops, trace, run, release, empty, bound, coverage, links, families⟩ :=
    deletion_rehangRepair_separated_common_normal_all_members_natural old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found separated notStop
  have boundary : FamilyEntries current committed.headers ∧ SaturatedBackMembers current committed.headers := by
    rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1
      moved region parents success (fun h => current.edge h h)]
    exact deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success
  obtain ⟨first, n, firstRun, firstEmpty, retained⟩ :=
    deletionAscentReleaseRun_first_sweep_retained_headers (I := current) shape rfl notStop run release
  intro vertex
  constructor
  · exact families head vertex
  · intro natural
    have prefixMember := entries_natural_members_lower current committed.headers boundary.1 boundary.2 natural
    let key := query vertex
    have captured : key ∈ first.body :=
      deletionSweepRun_closure_complete (by intro key _; simp [initial, initializeDeletionSweep]) firstRun firstEmpty
        (deletionInitialSweepClosure_covers_natural current registered query head committed.headers geometry.2
          boundary.1 boundary.2 (fun _ => rfl) [query source] natural)
    have oldHeaded : committed.headers key = some head :=
      findLoopHead_member_parent current.jungle committed.headers geometry.2 head prefixMember
    have finalHeaded := retained key captured
    rcases findLoopHead_owns_source current.jungle committed.headers geometry.2 vertex head with same | inner
    · have keySame : key = vertex := same
      exact TransitiveMembers.direct (keySame ▸ finalHeaded)
    · have different : key ≠ head := Ne.symm (geometry.1 key head oldHeaded).2
      have notEnclosed : ¬ TransitiveMembers committed.headers key head := by
        intro member
        have backward := transitive_members_strict current.jungle committed.headers (fun p v link => geometry.2 v p link) member
        have forward := geometry.2 key head oldHeaded
        omega
      have unchanged := deletionAscentReleaseRun_off_chain_members (I := current) shape run release key different notEnclosed vertex
      exact transitive_members_compose _ (TransitiveMembers.direct finalHeaded) (unchanged.mpr inner)

/-- The ACTUAL normal program retains immediate parent h at an original repaired-prefix direct child exactly when that child has a current return to h. -/
theorem deletion_rehangRepair_separated_common_normal_child_head_exact (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (head : V)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (separated : source ≠ target ∧ ¬ current.jungle.Anc source target ∧ ¬ current.jungle.Anc target source)
    (notStop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      let query := fun v => findLoopHead current.jungle committed.headers strict v head
      ¬ DeletionSweepShortcut current.jungle
        (initializeDeletionSweep current query head head committed.headers [] [query source])) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
    let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
    let guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
        (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.2
    let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
    ∀ key, committed.headers key = some head →
      (final.headers key = some head ↔ NaturalMembers current head key) := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  have guarded : ∀ key, key ∈ [query source] → committed.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact (nearestCommonHeader_separated_proper current.jungle committed.headers geometry.2
      (fun v p link => (geometry.1 v p link).1) source target head separated found).2.2.2.2
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  let ascent := executeSourceDeletionAscent current registered head committed.headers [query source] geometry.1 guarded
  let final := executeSourceDeletionNormal current registered head committed.headers [query source] geometry.1 guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head committed.headers [query source] geometry.1 guarded
  obtain ⟨iterations, pops, trace, run, release, _⟩ :=
    executeSourceDeletionNormal_runs current registered head committed.headers [query source] geometry.1 guarded notStop
  have shrinks := deletionAscentReleaseRun_members_old (I := current) shape run release
  have exactFamily := deletion_rehangRepair_separated_common_normal_family_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head found separated notStop
  intro key headed
  exact (header_members_original_child_iff current.jungle committed.headers _ geometry.2 shrinks headed).symm.trans
    (exactFamily key)


end LNF.Reducible
