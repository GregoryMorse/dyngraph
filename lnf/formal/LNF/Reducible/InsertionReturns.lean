module

public import LNF.Reducible.DeletionReturns
import LNF.Reducible.CommitHeaders

public section

/-! Whole inherited-member return and domination semantics for insertion
repair. Old cleared groups return in the current subtree; edge addition
preserves those paths. Every actual capture writes current returning keys,
so all resulting inherited members are current natural members. Full
parent/body reconstruction and caller enclosing extension are still required. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- Edge addition transports every retained old-real/current-subtree return. -/
theorem old_return_current_natural (old current : CollapseInputs V)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    {head v : V} (natural : NaturalMembers (rehungOldInputs old current) head v) :
    NaturalMembers current head v := by
  exact ⟨natural.1, localBody_mono inclusion natural.2⟩

/-- The source clearing itself supplies all current link-return premises. -/
theorem insertion_clearing_current_return_links (old current : CollapseInputs V) (oldValid : ValidInput old)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true) :
    let strict := maintained_strict_headers old registered unique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    OldReturnLinks current current state.headers
      (clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected) := by
  dsimp only
  intro v head link
  exact old_return_current_natural old current inclusion
    (clearing_old_return_links old current oldValid registered unique state forest moved region parents v head link)

/-- Whole stage execution preserves current return witnesses in insertion. -/
theorem insertion_rehangStages_current_return_links (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    OldReturnLinks current current state.headers result := by
  unfold rehangStages at success
  dsimp only at success
  exact deletion_repairStages_old_return_links current current valid registered state.headers _ _ _
    (insertion_clearing_current_return_links old current oldValid oldRegistered oldUnique state forest moved region parents inclusion)
    (fun _ _ edge => edge) success

/-- The actual returned overlay has current-natural direct links in insertion. -/
theorem insertion_rehangRepair_current_return_links (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    OldReturnLinks current current state.headers result.overlay := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved region parents success
  rw [same]
  exact insertion_rehangStages_current_return_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents inclusion executed

/-- All actual committed inherited insertion members have current return paths,
not merely the representative keys of completed real-headed records. -/
theorem insertion_rehangRepair_member_natural (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) {head v : V}
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v) :
    NaturalMembers current head v := by
  have returned := insertion_rehangRepair_current_return_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents inclusion success
  have same := rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest moved region parents success selfEdge
  rw [same] at member
  exact transitive_members_natural_of_links current (effectiveHeaders state.headers result.overlay.heads) returned member

/-- Insertion repair never has an extra member relative to an actual accepted
current oracle. Missing members still require the caller extension proof. -/
theorem insertion_rehangRepair_member_captured (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (unique : current.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) {oracle : CollapseState V} (oracleRun : collapse current = some oracle)
    {head v : V}
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v) :
    TransitiveMembers oracle.headers head v :=
  natural_members_captured current registered unique oracleRun
    (insertion_rehangRepair_member_natural old current oldValid valid oldRegistered oldUnique registered
      state forest moved region parents inclusion success selfEdge member)

/-- Whole R2 follows from actual insertion repair on a current HU graph.
Current member returns are derived; no correct new oracle is a premise. -/
theorem insertion_rehangRepair_dominance_nested (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    (reducible : HUreducible (collapseGraph current) none) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) :
    DominanceNested current (commitOverlay result.overlay result.demotions selfEdge state) := by
  have geometry := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered
    state forest moved region parents success selfEdge).1
  have returned : ∀ head v, TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v →
      NaturalMembers current head v := by
    intro head v member
    exact insertion_rehangRepair_member_natural old current oldValid valid oldRegistered oldUnique registered
      state forest moved region parents inclusion success selfEdge member
  refine ⟨?_, fun v parent link => (geometry v parent link).1, ?_⟩
  · intro head v member
    exact hu_natural_member_dominated current valid reducible (returned head v member)
  · intro head v member
    have natural := returned head v member
    exact (proper_ancestor_interval current.jungle (Ne.symm natural.1)).mp natural.2.1

end LNF.Reducible
