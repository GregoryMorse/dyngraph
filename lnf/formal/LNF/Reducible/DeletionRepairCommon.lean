module

public import LNF.Reducible.DeletionRepairedShortcut

@[expose] public section

/-! A review candidate for repaired TREE back-cross selection. The selector
uses the computed nearest common header only when a TREE repair was reported.
All other selector cases are literal. This module does not claim that the
original paper/program implements this policy or that its general final R1
proof is complete. It derives the missing pending guard and source-group
semantics from actual repair, rather than a correct current forest premise. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Proposed policy, kept separate from the immutable literal selector. -/
def chooseDeletionHeaderRepairAware (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) (repairedTree backCross : Bool) : Option (V × List V) :=
  if repairedTree = true ∧ backCross = true then
    (nearestCommonHeader J headers strict source target).map (fun head => (head, [findLoopHead J headers strict source head]))
  else chooseDeletionHeader J headers strict source target backCross

theorem chooseDeletionHeaderRepairAware_no_repair (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) (backCross : Bool) :
    chooseDeletionHeaderRepairAware J headers strict source target false backCross =
      chooseDeletionHeader J headers strict source target backCross := by simp [chooseDeletionHeaderRepairAware]

theorem chooseDeletionHeaderRepairAware_no_backcross (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) (repairedTree : Bool) :
    chooseDeletionHeaderRepairAware J headers strict source target repairedTree false =
      chooseDeletionHeader J headers strict source target false := by simp [chooseDeletionHeaderRepairAware]

theorem chooseDeletionHeaderRepairAware_backcross (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) :
    chooseDeletionHeaderRepairAware J headers strict source target true true =
      (nearestCommonHeader J headers strict source target).map (fun head => (head, [findLoopHead J headers strict source head])) := by
  simp [chooseDeletionHeaderRepairAware]

/-- The literal gap excludes both inclusive endpoint exceptions. -/
theorem nearestCommonHeader_backcross_proper (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (proper : ∀ v p, headers v = some p → J.Anc p v) (source target head : V)
    (gap : sourceDeletionBackCross J source target = true)
    (found : nearestCommonHeader J headers strict source target = some head) :
    head ≠ source ∧ head ≠ target ∧ TransitiveMembers headers head source ∧
      TransitiveMembers headers head target ∧ headers (findLoopHead J headers strict source head) = some head := by
  have geometry := nearestCommonHeader_geometry J headers strict proper source target head found
  have cross := sourceDeletionBackCross_geometry J source target gap
  have neSource : head ≠ source := by intro same; rw [same] at geometry; exact cross.2.1 geometry.2
  have neTarget : head ≠ target := by intro same; rw [same] at geometry; exact cross.2.2 geometry.1
  have paths := nearestCommonHeader_found J headers strict source target head found
  refine ⟨neSource, neTarget,
    (header_members_iff_transitive J headers (fun p v link => strict v p link) head source).mp ⟨neSource, paths.1⟩,
    (header_members_iff_transitive J headers (fun p v link => strict v p link) head target).mp ⟨neTarget, paths.2⟩, ?_⟩
  exact (nearestCommonHeader_pending_guard J headers strict source target head found).resolve_left neSource

/-- A successful candidate selection computes the actual singleton guard. -/
theorem chooseDeletionHeaderRepairAware_guard (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (proper : ∀ v p, headers v = some p → J.Anc p v) (source target head : V) (remaining : List V)
    (gap : sourceDeletionBackCross J source target = true)
    (selected : chooseDeletionHeaderRepairAware J headers strict source target true
      (sourceDeletionBackCross J source target) = some (head, remaining)) :
    nearestCommonHeader J headers strict source target = some head ∧
      remaining = [findLoopHead J headers strict source head] ∧
      ∀ key, key ∈ remaining → headers key = some head := by
  rw [gap, chooseDeletionHeaderRepairAware_backcross] at selected
  cases found : nearestCommonHeader J headers strict source target with
  | none => simp only [found, Option.map_none] at selected; contradiction
  | some chosen =>
    simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at selected
    obtain ⟨same, pending⟩ := selected
    subst chosen
    refine ⟨rfl, pending.symm, ?_⟩
    intro key queued
    rw [←pending] at queued
    have equal := List.mem_singleton.mp queued
    subst key
    exact (nearestCommonHeader_backcross_proper J headers strict proper source target head gap found).2.2.2.2

theorem deletion_rehangRepair_below_common_source_exact (old current : CollapseInputs V)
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
    (head : V) (gap : sourceDeletionBackCross current.jungle source target = true)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target = some head)
    {oracle : CollapseState V} (run : collapse current = some oracle) (inner v : V)
    (later : current.jungle.pre (some head) < current.jungle.pre (some inner))
    (sourceMember : TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers inner source) :
    TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers inner v ↔
      TransitiveMembers oracle.headers inner v := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  constructor
  · intro member
    apply Classical.byContradiction
    intro extra
    rcases deletion_rehangRepair_extra_target_chain old current oldValid valid oldRegistered oldUnique registered unique
      state oldInvariant.1 moved region parents source target single success (fun h => current.edge h h) run member extra with same | nested
    · have sourceBelow := header_reach_ancestor current.jungle committed.headers
        (fun v p link => (geometry.1 v p link).1) (transitive_members_reach sourceMember)
      rw [same] at sourceBelow
      exact (sourceDeletionBackCross_geometry current.jungle source target gap).2.2 sourceBelow
    · have above := nearestCommonHeader_nearest current.jungle committed.headers geometry.2 source target head found
        (transitive_members_reach sourceMember) (transitive_members_reach nested.2)
      have order := header_reach_pre current.jungle committed.headers (fun p v link => geometry.2 v p link) above
      omega
  · exact deletion_rehangRepair_no_missing old current oldValid valid oldRegistered oldUnique registered unique state oldInvariant.1
      moved region parents (single_deletion_edge_subset old current source target single) success (fun h => current.edge h h) run

theorem deletion_rehangRepair_common_query_natural_iff (old current : CollapseInputs V)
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
    (head : V) (gap : sourceDeletionBackCross current.jungle source target = true)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target = some head)
    : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let strict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2
      NaturalMembers current head (findLoopHead current.jungle committed.headers strict source head) ↔
        NaturalMembers current head source := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
  let representative := findLoopHead current.jungle committed.headers geometry.2 source head
  have proper := nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head gap found
  have sourceGeometry := nearestCommonHeader_geometry current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head found
  have representativeGeometry := findLoopHead_strict_subtree current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) head source sourceGeometry.1 proper.1
  constructor
  · intro representativeNatural
    by_cases same : source = representative
    · rw [same]; exact representativeNatural
    · have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
      have hu := deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
        moved region parents (single_deletion_edge_subset old current source target single) success
      obtain ⟨oracle, run⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
      obtain ⟨n, climb, bound⟩ := findLoopHead_run current.jungle committed.headers geometry.2 source head
      have member : TransitiveMembers committed.headers representative source :=
        (header_members_iff_transitive current.jungle committed.headers (fun p v link => geometry.2 v p link) representative source).mp
          ⟨Ne.symm same, climbRun_header_path climb⟩
      have later := proper_ancestor_pre_lt representativeGeometry.1 representativeGeometry.2
      have currentMember := (deletion_rehangRepair_below_common_source_exact old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found run representative source later member).mp member
      exact natural_members_nested current representativeNatural
        ((collapse_members_iff_natural current valid registered unique run representative source).mp currentMember)
  · intro sourceNatural
    exact deletion_guarded_lift_natural current valid committed.headers geometry.2 geometry.1 head head source representative
      (ancestor_refl current.jungle head) rfl (Or.inl proper.2.2.2.2) sourceNatural.2.2

theorem deletion_rehangRepair_common_first_shortcut_source_natural (old current : CollapseInputs V)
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
    (head : V) (gap : sourceDeletionBackCross current.jungle source target = true)
    (found : nearestCommonHeader current.jungle (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 source target = some head)
    (stop : let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
      let query := fun v => findLoopHead current.jungle committed.headers (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)).2 v head
      DeletionSweepShortcut current.jungle (initializeDeletionSweep current query head head committed.headers [] [query source])) :
    NaturalMembers current head source := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents success (fun h => current.edge h h)
  let query := fun v => findLoopHead current.jungle committed.headers geometry.2 v head
  let initial := initializeDeletionSweep current query head head committed.headers [] [query source]
  have proper := nearestCommonHeader_backcross_proper current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head gap found
  have sourceGeometry := nearestCommonHeader_geometry current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) source target head found
  have representativeGeometry := findLoopHead_strict_subtree current.jungle committed.headers geometry.2
    (fun v p link => (geometry.1 v p link).1) head source sourceGeometry.1 proper.1
  have seedNatural : ∀ key, key ∈ initial.queue → NaturalMembers current head key :=
    deletionSweepSeeds_natural current valid committed.headers geometry.2 geometry.1 query head head []
      (ancestor_refl current.jungle head) (fun _ => rfl)
  have pending : query source ∈ initial.remaining := by simp [initial, initializeDeletionSweep]
  obtain ⟨seed, queued, below⟩ := stop (query source) pending
  have representativeNatural := natural_members_tree_ancestor current valid representativeGeometry.1
    (Ne.symm representativeGeometry.2) below (seedNatural seed queued)
  exact (deletion_rehangRepair_common_query_natural_iff old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target single success head gap found).mp representativeNatural

/-- The proposed selection agrees with the literal first target-header
search whenever that search already has the required pending guard. -/
theorem firstAncestorHeader_common_of_pending_guard (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (proper : ∀ v p, headers v = some p → J.Anc p v) (source target head : V)
    (gap : sourceDeletionBackCross J source target = true)
    (found : firstAncestorHeader J headers strict source target = some head)
    (guarded : headers (findLoopHead J headers strict source head) = some head) :
    nearestCommonHeader J headers strict source target = some head := by
  obtain ⟨n, climb, bound⟩ := findLoopHead_run J headers strict source head
  have sourcePath : Reach (HeaderEdge headers) head source :=
    reach_trans (reach_edge guarded) (climbRun_header_path climb)
  have targetMember := (firstAncestorHeader_found J headers strict source target head found).1
  cases common : nearestCommonHeader J headers strict source target with
  | none =>
    exact False.elim ((nearestCommonHeader_none_iff J headers strict source target).mp common head
      ⟨sourcePath, transitive_members_reach targetMember⟩)
  | some chosen =>
    have chosenProper := nearestCommonHeader_backcross_proper J headers strict proper source target chosen gap common
    have chosenGeometry := nearestCommonHeader_geometry J headers strict proper source target chosen common
    have fromHead := nearestCommonHeader_nearest J headers strict source target chosen common
      sourcePath (transitive_members_reach targetMember)
    have fromChosen := firstAncestorHeader_nearest J headers strict source target head found
      chosenProper.2.2.2.1 chosenGeometry.1
    have order := header_reach_pre J headers (fun p v link => strict v p link) fromHead
    have reverse := header_reach_pre J headers (fun p v link => strict v p link) fromChosen
    have equalPre : J.pre (some head) = J.pre (some chosen) := Nat.le_antisymm order reverse
    have equal : head = chosen := Option.some.inj (J.pre_injective _ _ equalPre)
    subst chosen
    rfl

theorem chooseDeletionHeaderRepairAware_guarded_agreement (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (proper : ∀ v p, headers v = some p → J.Anc p v) (source target head : V)
    (gap : sourceDeletionBackCross J source target = true)
    (found : firstAncestorHeader J headers strict source target = some head)
    (guarded : headers (findLoopHead J headers strict source head) = some head) :
    chooseDeletionHeaderRepairAware J headers strict source target true (sourceDeletionBackCross J source target) =
      chooseDeletionHeader J headers strict source target (sourceDeletionBackCross J source target) := by
  have common := firstAncestorHeader_common_of_pending_guard J headers strict proper source target head gap found guarded
  rw [gap, chooseDeletionHeaderRepairAware_backcross, chooseDeletionHeader_backcross, common, found]

/-- Execute unchanged source sweeps and release after a candidate common
selection, deriving every queue guard from the actual header search. -/
def executeSourceDeletionRepairCommonNormal (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (source target head : V) (gap : sourceDeletionBackCross I.jungle source target = true)
    (found : nearestCommonHeader I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source target = some head)
    (notStop : let query := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] [query source])) : DeletionReleaseState V :=
  let strict := deletionAscent_initial_strict I.jungle headers proper
  let query := fun key => findLoopHead I.jungle headers strict key head
  have guarded : ∀ key, key ∈ [query source] → headers key = some head := by
    intro key queued
    have same := List.mem_singleton.mp queued
    subst key
    exact (nearestCommonHeader_backcross_proper I.jungle headers strict
      (fun v p link => (proper v p link).1) source target head gap found).2.2.2.2
  executeSourceDeletionNormal I registered head headers [query source] proper guarded notStop

/-- Actual candidate execution completes with finite disjoint pop traces
and preserves the frozen query map. No final exactness is assumed. -/
theorem executeSourceDeletionRepairCommonNormal_spec (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (source target head : V) (gap : sourceDeletionBackCross I.jungle source target = true)
    (found : nearestCommonHeader I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source target = some head)
    (notStop : let query := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] [query source])) :
    let query := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
    let initial := initializeDeletionSweep I query head head headers [] [query source]
    let final := executeSourceDeletionRepairCommonNormal I registered headers proper source target head gap found notStop
    ∃ ascent iterations pops trace,
      DeletionAscentRun I query head head initial ascent iterations pops ∧
      DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧
      final.queue = [] ∧ iterations ≤ I.vertices.length ∧ pops + trace.length ≤ I.vertices.length ∧
      (ascent.state.body ++ trace).Nodup ∧ FrozenQueryUpdate I.jungle headers final.headers head := by
  unfold executeSourceDeletionRepairCommonNormal
  dsimp only
  let strict := deletionAscent_initial_strict I.jungle headers proper
  let query := fun key => findLoopHead I.jungle headers strict key head
  have guarded : ∀ key, key ∈ [query source] → headers key = some head := by
    intro key queued
    have same := List.mem_singleton.mp queued
    subst key
    exact (nearestCommonHeader_backcross_proper I.jungle headers strict
      (fun v p link => (proper v p link).1) source target head gap found).2.2.2.2
  obtain ⟨iterations, pops, trace, run, release, empty, iterationsBound, popsBound, unique, frozen⟩ :=
    executeSourceDeletionNormal_runs I registered head headers [query source] proper guarded notStop
  exact ⟨_, iterations, pops, trace, run, release, empty, iterationsBound, popsBound, unique, frozen⟩

end LNF.Reducible
