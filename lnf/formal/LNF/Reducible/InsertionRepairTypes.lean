module

public import LNF.Reducible.InsertionReturns

public section

/-! Complete insertion-repair type and counter agreement, including the
old unaffected reducible headers omitted by previous type lemmas. The one
inserted edge targets the moved region; other noncandidate back incidences
are framed. Full parent/body equality is still a caller obligation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem single_insertion_edge_superset (old current : CollapseInputs V) (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) :
    ∀ a b, old.edge a b = true → current.edge a b = true := by
  intro a b edge
  rw [single]
  split
  · rfl
  · exact edge

theorem single_insertion_edge_frame (old current : CollapseInputs V) (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) :
    ∀ a b, (a, b) ≠ (source, target) → old.edge a b = current.edge a b := by
  intro a b different
  have notUpdated : ¬ (a = source ∧ b = target) := by
    rintro ⟨rfl, rfl⟩
    exact different rfl
  rw [single, if_neg notUpdated]

theorem single_insertion_diagonal (old current : CollapseInputs V) (source target : V) (different : source ≠ target)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) :
    ∀ head, current.edge head head = old.edge head head := by
  intro head
  have notUpdated : ¬ (head = source ∧ head = target) := by
    rintro ⟨left, right⟩
    exact different (left.symm.trans right)
  rw [single, if_neg notUpdated]

/-- An old reducible unaffected header still has a genuine current member
on insertion, even before the caller extends its body with the new edge. -/
theorem insertion_unaffected_reducible_natural (old current : CollapseInputs V) (oldValid : ValidInput old)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true) (head : V)
    (outside : head ∉ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old registered unique state forest) state.types old.vertices moved)
    (oldReducible : state.types head = .reducible) : ∃ v, NaturalMembers current head v := by
  have evidence := forest
  obtain ⟨oracle, executed, headers, types⟩ := evidence
  have oracleReducible : oracle.types head = .reducible := (congrFun types head).symm.trans oldReducible
  obtain ⟨source, edge, back⟩ := (collapse_reducible_type_iff_back old oldValid registered unique executed head).mp oracleReducible
  have guard := (staticBack_iff old source head).mp back
  have natural : NaturalMembers old head source :=
    ⟨guard.1, guard.2, reach_edge ⟨guard.2, ancestor_refl old.jungle head, edge⟩⟩
  have member : TransitiveMembers state.headers head source := by
    rw [headers]
    exact natural_members_captured old registered unique executed natural
  exact ⟨source, old_return_current_natural old current inclusion
    (unaffected_member_old_return old current oldValid registered unique state forest moved region parents head source outside member)⟩

/-- No affected-set demotion can change an old unaffected reducible type. -/
theorem rehangRepair_unaffected_reducible_type (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (head : V)
    (outside : head ∉ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved)
    (oldReducible : state.types head = .reducible) (selfEdge : V → Bool) :
    (commitOverlay result.overlay result.demotions selfEdge state).types head = .reducible := by
  obtain ⟨overlay, _, _, demotions⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved region parents success
  have notDemoted : head ∉ result.demotions := by
    intro included
    rw [demotions, demotedHeaders_mem] at included
    exact outside included.1
  rw [commitOverlay_types_exact, if_neg notDemoted]
  split
  · rfl
  · exact oldReducible

/-- Complete type equality for actual non-self adopting insertion repair.
Every old reducible, affected, new-candidate and noncandidate case is covered.
The oracle is an actual current program output, not a desired repair state. -/
theorem insertion_rehangRepair_oracle_types (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (different : source ≠ target) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    {oracle : CollapseState V} (oracleRun : collapse current = some oracle) :
    ∀ head, (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).types head = oracle.types head := by
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have reducible := (j_reducible_iff_augmented_hu current valid registered unique).mp ⟨oracle, oracleRun⟩
  have diagonal := single_insertion_diagonal old current source target different single
  intro head
  classical
  by_cases affected : head ∈ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved
  · obtain ⟨reference, referenceRun, exactTypes⟩ := rehangRepair_affected_oracle_types old current valid oldRegistered oldUnique
      registered sameRegistry state forest moved region parents success reducible
    have same : reference = oracle := Option.some.inj (referenceRun.symm.trans oracleRun)
    subst reference
    exact exactTypes head affected
  · by_cases oldReducible : state.types head = .reducible
    · obtain ⟨member, natural⟩ := insertion_unaffected_reducible_natural old current oldValid oldRegistered oldUnique state forest
        moved region parents (single_insertion_edge_superset old current source target single) head affected oldReducible
      have oracleReducible := (collapse_reducible_type_iff_back current valid registered unique oracleRun head).mpr
        (natural_member_has_back current natural)
      exact (rehangRepair_unaffected_reducible_type old current oldRegistered oldUnique registered state forest moved region parents
        success head affected oldReducible _).trans oracleReducible.symm
    · by_cases candidate : head ∈ repairCandidates old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved
      · obtain ⟨reference, referenceRun, exactTypes⟩ := rehangRepair_new_header_oracle_types old current valid oldRegistered oldUnique
          registered sameRegistry diagonal state forest moved region parents success reducible
        have same : reference = oracle := Option.some.inj (referenceRun.symm.trans oracleRun)
        subst reference
        exact exactTypes head oldReducible candidate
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
          have evidence := forest
          obtain ⟨oldOracle, oldRun, _, types⟩ := evidence
          have oldOracleReducible := (collapse_reducible_type_iff_back old oldValid oldRegistered oldUnique oldRun head).mpr
            ⟨vertex, oldBack⟩
          exact oldReducible ((congrFun types head).trans oldOracleReducible)
        have empty : oracle.bodies head = [] := by
          apply Classical.byContradiction
          intro nonempty
          exact noBack ((collapse_reducible_type_iff_back current valid registered unique oracleRun head).mp
            ((collapse_type_invariant current registered unique oracleRun).reducibleExact head |>.mpr nonempty))
        rw [rehangRepair_noncandidate_type_frame old current oldRegistered oldUnique registered state forest moved region parents head
          candidate success, maintained_nonreducible_type old oldRegistered oldUnique state forest head oldReducible,
          collapse_types_exact current registered unique oracleRun head, empty, diagonal head]
        rfl

/-- Actual non-self adopting insertion repair derives its result and full
R2--R3 from current HU and primitive old R1/counts. No accepted new oracle,
correct repaired forest, or inherited-return hypothesis is an input.
The missing R1 parent/body equality is still the joint caller obligation. -/
theorem insertion_rehangRepair_r2_r3 (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (different : source ≠ target) (targetMoved : target ∈ moved)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (reducible : HUreducible (collapseGraph current) none) :
    ∃ result, rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result ∧
      DominanceNested current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) ∧
      ∃ oracle, collapse current = some oracle ∧
        TypesCountsExact current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) oracle.bodies := by
  obtain ⟨result, executed⟩ := rehangRepair_hu_accepts old current valid oldRegistered oldUnique registered
    state oldInvariant.1 moved region parents reducible
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current valid registered unique).mpr reducible
  have types := insertion_rehangRepair_oracle_types old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant.1 moved region parents source target different targetMoved single executed oracleRun
  have semantic := collapse_types_counts_exact current registered unique oracleRun
  refine ⟨result, executed, insertion_rehangRepair_dominance_nested old current oldValid valid oldRegistered oldUnique registered
    state oldInvariant.1 moved region parents (single_insertion_edge_superset old current source target single) reducible executed _,
    oracle, oracleRun, rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry state oldInvariant.1
      oldInvariant.2 moved region parents executed, ?_, ?_⟩
  · intro head
    rw [types head]
    exact semantic.reducible head
  · intro head
    rw [types head]
    exact semantic.self head

end LNF.Reducible
