module

public import LNF.Reducible.RepairEntries
import LNF.Reducible.DeletionRepairTypes
import LNF.Reducible.ClearFamilies
import LNF.Reducible.CommitHeaders

public section

/-! Actual deletion-repair completeness and exact HU verdict. Primitive old
forest, valid inputs, D2, and the real-edge subset derive initial nonback
entry closure. The computed K captures all back sources, including old
noncandidate sources. This yields every current natural member and derives
HU from any successful repair; no new oracle or correct repair is assumed.
Extra members can still depend on the deleted edge, so full caller R1 must
also prove their release. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The actual computed clearing and K sequence derive complete current
real entry closure and all current back-source membership. -/
theorem deletion_rehangStages_entries_back (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true) {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    FamilyEntries current (effectiveHeaders state.headers result.heads) ∧
      SaturatedBackMembers current (effectiveHeaders state.headers result.heads) := by
  unfold rehangStages at success
  dsimp only at success
  have initialEntries := deletion_clearing_nonback_entries old current oldValid oldRegistered oldUnique
    state forest moved region parents inclusion
  have stage := repairStages_entry_members current valid registered state.headers _ _ _ initialEntries success
  have processed := repairStages_back_members current valid registered state.headers _ _ _ initialEntries success
  have saturated : SaturatedBackMembers current (effectiveHeaders state.headers result.heads) := by
    intro source head edge back
    by_cases candidate : head ∈ repairCandidates old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved
    · exact processed head source candidate edge back
    · have oldEdge := inclusion source head edge
      have same := outside_candidates_back_guard old current oldRegistered oldUnique state forest moved region parents
        source head candidate oldEdge
      have oldBack : staticBack old source head = true := same.trans back
      have guard := (staticBack_iff old source head).mp oldBack
      have natural : NaturalMembers old head source :=
        ⟨guard.1, guard.2, reach_edge ⟨guard.2, ancestor_refl old.jungle head, oldEdge⟩⟩
      have evidence := forest
      obtain ⟨oracle, executed, headers, _⟩ := evidence
      have oldMember : TransitiveMembers state.headers head source := by
        rw [headers]
        exact natural_members_captured old oldRegistered oldUnique executed natural
      have outside : head ∉ affectedSet old.jungle current.jungle state.headers
          (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved := by
        intro affected
        exact candidate ((repairCandidates_mem old.jungle current.jungle state.headers
          (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved oldRegistered head).mpr
            (Or.inr (Or.inl affected)))
      exact stage.2 head source ((maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle
        moved region parents head source).mpr ⟨outside, oldMember⟩)
  exact ⟨nonback_back_family_entries current _ stage.1 saturated, saturated⟩

/-- Complete real entries and back sources belong to the actual returned
overlay, not a desired oracle forest supplied as a premise. -/
theorem deletion_rehangRepair_entries_back (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    FamilyEntries current (effectiveHeaders state.headers result.overlay.heads) ∧
      SaturatedBackMembers current (effectiveHeaders state.headers result.overlay.heads) := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved region parents success
  rw [same]
  exact deletion_rehangStages_entries_back old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents inclusion executed

/-- Every current natural member occurs in the actual ordered deletion
repair commit, with no current HU or accepted current oracle premise. -/
theorem deletion_rehangRepair_natural_lower (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) {head v : V} (natural : NaturalMembers current head v) :
    TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v := by
  have boundaries := deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents inclusion success
  rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest moved region parents success selfEdge]
  exact entries_natural_members_lower current _ boundaries.1 boundaries.2 natural

/-- Deletion repair has no missing members relative to any actual accepted
current collapse. Extras, handled by the caller release, remain possible. -/
theorem deletion_rehangRepair_no_missing (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (unique : current.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) {oracle : CollapseState V} (oracleRun : collapse current = some oracle)
    {head v : V} (member : TransitiveMembers oracle.headers head v) :
    TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v :=
  deletion_rehangRepair_natural_lower old current oldValid valid oldRegistered oldUnique registered state forest moved region parents
    inclusion success selfEdge (collapse_members_return current valid registered unique oracleRun member)

/-- Successful actual deletion repair proves current HU, accounting for
both complete real entries and current virtual-root entries. -/
theorem deletion_rehangRepair_success_hu (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    HUreducible (collapseGraph current) none := by
  have boundaries := deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents inclusion success
  have proper := (rehangRepair_overlay_invariant old current oldRegistered oldUnique registered state forest moved region parents success).1
  exact entries_saturation_hu current valid (effectiveHeaders state.headers result.overlay.heads)
    (fun v parent link => (proper v parent link).1) boundaries.1 boundaries.2

/-- The actual total deletion repair accepts exactly the current HU graph,
not merely sound rejection or conditional acceptance under an HU premise. -/
theorem deletion_rehangRepair_acceptance_iff_hu (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true) :
    (∃ result, rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) ↔
      HUreducible (collapseGraph current) none := by
  constructor
  · rintro ⟨result, executed⟩
    exact deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered
      state forest moved region parents inclusion executed
  · exact rehangRepair_hu_accepts old current valid oldRegistered oldUnique registered state forest moved region parents

/-- The exact None verdict agrees with current non-HU, independently of
any successful new oracle supplied by a caller. -/
theorem deletion_rehangRepair_rejection_iff_not_hu (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true) :
    rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = none ↔
      ¬ HUreducible (collapseGraph current) none := by
  constructor
  · exact rehangRepair_rejection_not_hu old current valid oldRegistered oldUnique registered state forest moved region parents
  · intro nonHU
    cases executed : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents with
    | none => rfl
    | some result =>
      exact False.elim (nonHU (deletion_rehangRepair_success_hu old current oldValid valid oldRegistered oldUnique registered
        state forest moved region parents inclusion executed))

/-- Precise membership band for actual deletion repair: all current natural
members are included, and all included members return through old real
edges inside the current subtree. No whole current forest is assumed. -/
theorem deletion_rehangRepair_member_bounds (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) (head v : V) :
    (NaturalMembers current head v → TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v) ∧
      (TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v →
        NaturalMembers (rehungOldInputs old current) head v) :=
  ⟨deletion_rehangRepair_natural_lower old current oldValid valid oldRegistered oldUnique registered state forest moved region parents
      inclusion success selfEdge,
    deletion_rehangRepair_member_old_return old current oldValid valid oldRegistered oldUnique registered state forest moved region parents
      inclusion success selfEdge⟩

end LNF.Reducible
