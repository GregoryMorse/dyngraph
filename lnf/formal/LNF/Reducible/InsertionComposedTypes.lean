module

public import LNF.Reducible.InsertionEnclosingTypes
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionCommittedForest

public section

/-!
Global live-edge classification and current semantic R2/R3 for the ACTUAL
commit of both adopting insertion forest phases. The four repair cases derive
classification without current HU or a current oracle. The literal enclosing
phase preserves that whole type function. Current HU derives the real collapse
witness and dominance; exact composed counters complete semantic R3.
Whole current header/family equality and the preceding driver remain open.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Every actual first-phase committed type has the CURRENT live-edge
classification. Affected, unaffected old RED, new-candidate and noncandidate
cases are all covered. No current HU, current oracle or desired family is
supplied. Non-self insertion keeps the diagonal, and its target is moved. -/
theorem insertion_rehangRepair_commit_type (old current : CollapseInputs V)
    (oldValid : ValidInput old)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (different : source ≠ target) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    ∀ head,
      ((commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).types head = .reducible ↔
        ∃ v, current.edge v head = true ∧ staticBack current v head = true) ∧
      (¬ (∃ v, current.edge v head = true ∧ staticBack current v head = true) →
        (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).types head =
          if current.edge head head then .self else .nonheader) := by
  have diagonal := single_insertion_diagonal old current source target different single
  intro head
  classical
  by_cases affected : head ∈ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved
  · exact rehangRepair_affected_commit_type old current oldRegistered oldUnique registered state forest moved
      region parents success head affected
  · by_cases oldRed : state.types head = .reducible
    · obtain ⟨member, natural⟩ := insertion_unaffected_reducible_natural old current oldValid oldRegistered oldUnique
        state forest moved region parents (single_insertion_edge_superset old current source target single) head affected oldRed
      have back := natural_member_has_back current natural
      have red := rehangRepair_unaffected_reducible_type old current oldRegistered oldUnique registered state forest
        moved region parents success head affected oldRed (fun h => current.edge h h)
      exact ⟨⟨fun _ => back, fun _ => red⟩, fun absent => False.elim (absent back)⟩
    · have fallback : state.types head = if current.edge head head then .self else .nonheader := by
        rw [diagonal]
        exact maintained_nonreducible_type old oldRegistered oldUnique state forest head oldRed
      by_cases candidate : head ∈ repairCandidates old.jungle current.jungle state.headers
          (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved
      · have typed := rehangRepair_new_header_type old current oldRegistered oldUnique registered state forest moved
          region parents success head oldRed candidate
        exact ⟨typed.1, fun absent => (typed.2 absent).trans fallback⟩
      · have noBack : ¬ ∃ vertex, current.edge vertex head = true ∧ staticBack current vertex head = true := by
          rintro ⟨vertex, edge, back⟩
          have notUpdated : (vertex, head) ≠ (source, target) := by
            intro same
            have atTarget : head = target := congrArg Prod.snd same
            subst head
            exact candidate ((repairCandidates_mem old.jungle current.jungle state.headers
              (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved oldRegistered target).mpr
                (Or.inl targetMoved))
          have incidence := outside_candidates_back_edges old current oldRegistered oldUnique state forest moved region parents
            (source, target) (single_insertion_edge_frame old current source target single) vertex head notUpdated candidate
          have oldIncidence : (old.edge vertex head && staticBack old vertex head) = true :=
            incidence.trans (by rw [edge, back]; rfl)
          have oldBack : old.edge vertex head = true ∧ staticBack old vertex head = true := by
            simpa only [Bool.and_eq_true] using oldIncidence
          obtain ⟨oldOracle, oldRun, _, types⟩ := forest
          have oldOracleRed := (collapse_reducible_type_iff_back old oldValid oldRegistered oldUnique oldRun head).mpr
            ⟨vertex, oldBack⟩
          exact oldRed ((congrFun types head).trans oldOracleRed)
        have frame := rehangRepair_noncandidate_type_frame old current oldRegistered oldUnique registered state forest
          moved region parents head candidate success (fun h => current.edge h h)
        exact ⟨⟨fun red => False.elim (oldRed (frame.symm.trans red)), fun back => False.elim (noBack back)⟩,
          fun _ => frame.trans fallback⟩

/-- Whole ACTUAL two-phase success derives BOTH real executions and
CURRENT live-edge classification at EVERY committed header, including all
non-affected headers. Current HU, a current oracle and component success
are not premises. The enclosing phase's complete type frame is derived. -/
theorem adoptingInsertionForestStages_commit_type (old current : CollapseInputs V)
    (oldValid : ValidInput old)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (different : source ≠ target) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final) :
    ∀ head,
      ((commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).types head = .reducible ↔
        ∃ v, current.edge v head = true ∧ staticBack current v head = true) ∧
      (¬ (∃ v, current.edge v head = true ∧ staticBack current v head = true) →
        (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).types head =
          if current.edge head head then .self else .nonheader) := by
  obtain ⟨repaired, repairRun, types⟩ := adoptingInsertionForestStages_commit_types_frame old current
    oldRegistered oldUnique registered state forest moved region parents source target success (fun h => current.edge h h)
  intro head
  rw [types]
  exact insertion_rehangRepair_commit_type old current oldValid oldRegistered oldUnique registered state forest
    moved region parents source target different targetMoved single repairRun head

/-- Primitive current HU DERIVES the actual current collapse witness.
EVERY actual composed committed type equals its current static type; no
current oracle, desired map or component execution is an input. Whole
header/family equality and Some-implies-HU are separate obligations. -/
theorem adoptingInsertionForestStages_oracle_types (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (different : source ≠ target) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final) :
    ∃ oracle, collapse current = some oracle ∧
      (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).types = oracle.types := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr hu
  have classified := adoptingInsertionForestStages_commit_type old current oldValid oldRegistered oldUnique registered
    state forest moved region parents source target different targetMoved single success
  refine ⟨oracle, oracleRun, ?_⟩
  funext head
  have staticTypes := collapse_reducible_type_iff_back current valid registered unique oracleRun head
  classical
  by_cases back : ∃ v, current.edge v head = true ∧ staticBack current v head = true
  · exact ((classified head).1.mpr back).trans (staticTypes.mpr back).symm
  · have empty : oracle.bodies head = [] := by
      apply Classical.byContradiction
      intro nonempty
      exact back (staticTypes.mp ((collapse_type_invariant current registered unique oracleRun).reducibleExact head |>.mpr nonempty))
    rw [(classified head).2 back, collapse_types_exact current registered unique oracleRun head, empty]
    rfl

/-- Semantic R3 for the ACTUAL ordered commit after BOTH accepting phases:
EVERY current static type and BOTH exact current counters. The current
oracle is derived from HU, and all commit accounting from whole success.
No current correct forest, desired body or supplied intermediate run is input. -/
theorem adoptingInsertionForestStages_types_counts_exact (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (forest : ForestExact old state) (exactCounts : CountsExact old.vertices state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (different : source ≠ target) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final) :
    ∃ oracle, collapse current = some oracle ∧
      (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).types = oracle.types ∧
      TypesCountsExact current (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state) oracle.bodies := by
  obtain ⟨oracle, oracleRun, types⟩ := adoptingInsertionForestStages_oracle_types old current oldValid valid
    oldRegistered oldUnique registered sameRegistry state forest moved region parents source target different targetMoved single hu success
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have semantic := collapse_types_counts_exact current registered unique oracleRun
  have counts := adoptingInsertionForestStages_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry
    state forest exactCounts moved region parents source target success (fun h => current.edge h h)
  refine ⟨oracle, oracleRun, types, counts, ?_, ?_⟩
  · intro head
    rw [types]
    exact semantic.reducible head
  · intro head
    rw [types]
    exact semantic.self head

/-- R2 for the ACTUAL composed committed header map in ALL adopted TREE
cases. Actual successful validation derives every maintained member's
current natural return, and primitive current HU derives dominance.
Parent ancestry and strict intervals follow from those actual returns. -/
theorem adoptingInsertionForestStages_dominance_nested (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) (selfEdge : V → Bool) :
    DominanceNested current (commitOverlay final.overlay final.demotions selfEdge state) := by
  have shape := adoptingInsertionForestStages_committed_validated_shape old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success selfEdge
  refine ⟨?_, ?_, ?_⟩
  · intro head v member
    exact hu_natural_member_dominated current valid hu (shape.2 head v member)
  · intro v parent link
    exact (shape.2 parent v (TransitiveMembers.direct link)).2.1
  · intro head v member
    have natural := shape.2 head v member
    exact (proper_ancestor_interval current.jungle (Ne.symm natural.1)).mp natural.2.1

/-- Primitive current HU DERIVES an ACTUAL accepted two-phase action and
semantic R2/R3 for its ACTUAL commit in EVERY adopted TREE case. The TREE
rank derives non-self geometry; the new subtree derives target membership;
the current collapse/type/count witness is computed internally. No
source-loop case condition, current oracle, desired map, component run or
complete current family is supplied. Whole R1 and the full driver remain open. -/
theorem adoptingInsertionForestStages_hu_r2_r3 (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) :
    ∃ final, adoptingInsertionForestStages old current oldRegistered oldUnique registered state oldInvariant.1 moved
        (Or.inr ⟨target, subtree⟩) parents source target = some final ∧
      DominanceNested current (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state) ∧
      ∃ oracle, collapse current = some oracle ∧
        (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).types = oracle.types ∧
        TypesCountsExact current (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state) oracle.bodies := by
  have different : source ≠ target := by
    have earlier := current.jungle.parent_strict target
    rw [adopted] at earlier
    intro equal
    rw [equal] at earlier
    omega
  have targetMoved := (subtree target).mpr (ancestor_refl current.jungle target)
  obtain ⟨final, accepted, _, _⟩ := adoptingInsertionForestStages_hu_accepts old current oldValid valid oldRegistered oldUnique
    registered state oldInvariant.1 moved source target adopted subtree parents single hu
  obtain ⟨oracle, oracleRun, types, counts⟩ := adoptingInsertionForestStages_types_counts_exact old current oldValid valid
    oldRegistered oldUnique registered sameRegistry state oldInvariant.1 oldInvariant.2 moved (Or.inr ⟨target, subtree⟩)
    parents source target different targetMoved single hu accepted
  exact ⟨final, accepted, adoptingInsertionForestStages_dominance_nested old current oldValid valid oldRegistered oldUnique
    registered state oldInvariant.1 moved source target adopted subtree parents single hu accepted (fun h => current.edge h h),
    oracle, oracleRun, types, counts⟩

end LNF.Reducible
