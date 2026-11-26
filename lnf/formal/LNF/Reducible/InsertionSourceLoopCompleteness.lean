module

public import LNF.Reducible.InsertionSourceLoopEntries
import LNF.Reducible.ClearFamilies
import LNF.Reducible.CommitHeaders
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
Whole insertion-repair family completeness in the source-loop case.
The ACTUAL computed prefix closes the inserted pair boundary. The UNMODIFIED
entire suffix retains every family and covers all current back sources,
including omitted candidates, so every current natural family is exact.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Full current family entries and EVERY back source follow from literal
whole stage success when the source's current natural loop contains target.
All candidate, omitted-candidate and inherited-family obligations are derived
from actual prefix/suffix execution and primitive old R1, not oracle outputs. -/
theorem insertion_source_loop_rehangStages_entries_back (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) (sourceLoop : NaturalMembers current source target) {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    FamilyEntries current (effectiveHeaders state.headers result.heads) ∧
      SaturatedBackMembers current (effectiveHeaders state.headers result.heads) := by
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let remaining := insertionRepairSuffix old.jungle current.jungle state.headers strict state.types old.vertices moved source
  have prefixResult := insertion_source_loop_prefix_entries old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single reducible sourceLoop success
  dsimp only at prefixResult
  obtain ⟨middle, middleProper, _, continued, entries, kept, _, prefixBack⟩ := prefixResult
  have stage := repairStages_entry_members current valid registered state.headers remaining middle middleProper entries continued
  have processed := repairStages_back_members current valid registered state.headers remaining middle middleProper entries continued
  have saturated : SaturatedBackMembers current (effectiveHeaders state.headers result.heads) := by
    intro a head edge back
    by_cases candidate : head ∈ repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
    · rw [insertionRepairPrefix_suffix old.jungle current.jungle state.headers strict state.types old.vertices moved source] at candidate
      rcases List.mem_append.mp candidate with early | later
      · have headLater := ((insertionRepairPrefix_mem old.jungle current.jungle state.headers strict state.types old.vertices moved
          oldRegistered oldUnique source head).mp early).2
        exact stage.2 head a (prefixBack a head edge back headLater)
      · exact processed head a later edge back
    · have notUpdated : ¬ (a = source ∧ head = target) := by
        rintro ⟨sameSource, sameTarget⟩
        have updatedBack : staticBack current source target = true := by
          simpa only [sameSource, sameTarget] using back
        have reverse := ((ancestor_iff_interval current.jungle target source).mp
          ((staticBack_iff current source target).mp updatedBack).2).1
        have forward := current.jungle.parent_strict target
        rw [adopted] at forward
        omega
      have oldEdge : old.edge a head = true := by
        rw [single a head, if_neg notUpdated] at edge
        exact edge
      have same := outside_candidates_back_guard old current oldRegistered oldUnique state forest moved region parents
        a head candidate oldEdge
      have oldBack : staticBack old a head = true := same.trans back
      have guard := (staticBack_iff old a head).mp oldBack
      have natural : NaturalMembers old head a :=
        ⟨guard.1, guard.2, reach_edge ⟨guard.2, ancestor_refl old.jungle head, oldEdge⟩⟩
      have evidence := forest
      obtain ⟨oracle, oldRun, oldHeaders, _⟩ := evidence
      have oldMember : TransitiveMembers state.headers head a := by
        rw [oldHeaders]
        exact natural_members_captured old oldRegistered oldUnique oldRun natural
      have outside : head ∉ affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved := by
        intro affected
        exact candidate ((repairCandidates_mem old.jungle current.jungle state.headers strict state.types old.vertices moved
          oldRegistered head).mpr (Or.inr (Or.inl affected)))
      exact stage.2 head a (kept head a ((maintained_clearing_members_exact old oldRegistered oldUnique state forest
        current.jungle moved region parents head a).mpr ⟨outside, oldMember⟩))
  exact ⟨nonback_back_family_entries current _ stage.1 saturated, saturated⟩

/-- The actual returned repair inherits full current family entries and
back-source saturation through its literal stage/overlay relation. -/
theorem insertion_source_loop_rehangRepair_entries_back (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) (sourceLoop : NaturalMembers current source target) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    FamilyEntries current (effectiveHeaders state.headers result.overlay.heads) ∧
      SaturatedBackMembers current (effectiveHeaders state.headers result.overlay.heads) := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents success
  rw [same]
  exact insertion_source_loop_rehangStages_entries_back old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single reducible sourceLoop executed

/-- The WHOLE committed actual repair has EXACT current natural families
at EVERY header in the source-loop case, including earlier enclosing headers.
This is both bounds for every inherited member, with no current oracle input.
Types/counts, the other insertion case and full caller are separate. -/
theorem insertion_source_loop_rehangRepair_members_exact (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) (sourceLoop : NaturalMembers current source target) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) (selfEdge : V → Bool) :
    ∀ head v, (TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v ↔
      NaturalMembers current head v) := by
  have boundaries := insertion_source_loop_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single reducible sourceLoop success
  intro head v
  constructor
  · exact insertion_rehangRepair_member_natural old current oldValid valid oldRegistered oldUnique registered
      state forest moved (Or.inr ⟨target, subtree⟩) parents
      (single_insertion_edge_superset old current source target single) success selfEdge
  · intro natural
    rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents success selfEdge]
    exact entries_natural_members_lower current _ boundaries.1 boundaries.2 natural

/-- Primitive current HU DERIVES actual accepted repair and EVERY complete
committed natural family in the source-loop case. Success, completed suffix,
entry boundary, saturated seeds and wanted current map are outputs. -/
theorem insertion_source_loop_hu_repair_members_exact (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) (sourceLoop : NaturalMembers current source target) :
    ∃ result, rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result ∧
      ∀ head v, (TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers head v ↔
        NaturalMembers current head v) := by
  obtain ⟨result, success⟩ := rehangRepair_hu_accepts old current valid oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents reducible
  exact ⟨result, success, insertion_source_loop_rehangRepair_members_exact old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single reducible sourceLoop success
    (fun h => current.edge h h)⟩

end LNF.Reducible
