module

public import LNF.Reducible.InsertionPrefixOldOrigin
import LNF.Reducible.ClearFamilies
import LNF.Reducible.InsertionRepairTypes

public section

/-!
Current capture anchors transported through the ACTUAL insertion prefix.
Old origins and clearing equivalence are derived from literal whole repair.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Primitive current HU derives every earlier enclosing-family anchor for
a natural capture at or before source rank in the actual executed prefix.
The old path anchor is transported through computed clearing and the proved
exact prefix frame. Neither OLD origins nor a wanted mid-map are inputs. -/
theorem insertion_rehangStages_prefix_capture_anchor (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let remaining := insertionRepairSuffix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∃ middle, ∃ middleProper : ProperEffective current.jungle state.headers middle,
      repairStages current registered state.headers first initial proper = some middle ∧
      repairStages current registered state.headers remaining middle middleProper = some result ∧
      ∀ head outer key, current.jungle.pre (some head) ≤ current.jungle.pre (some source) →
        current.jungle.pre (some outer) < current.jungle.pre (some head) →
        TransitiveMembers (effectiveHeaders state.headers middle.heads) outer key →
        NaturalMembers current head key →
        TransitiveMembers (effectiveHeaders state.headers middle.heads) outer head := by
  dsimp only
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  have certificate := insertion_rehangStages_prefix_earlier_frame old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success
  dsimp only at certificate
  obtain ⟨middle, middleProper, executed, continued, origins, frame⟩ := certificate
  refine ⟨middle, middleProper, executed, continued, ?_⟩
  intro head outer key headBound before member natural
  have outerBound : current.jungle.pre (some outer) ≤ current.jungle.pre (some source) := by omega
  have origin := origins outer key outerBound member
  have oldAnchor := old_family_current_natural_anchor old current oldValid valid oldRegistered oldUnique
    state forest (single_insertion_edge_superset old current source target single) reducible
    outer head key before origin.2 natural
  have initialMember := (maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle
    moved region parents outer head).mpr ⟨origin.1, oldAnchor⟩
  exact (frame outer head outerBound).mp initialMember

/-- The actual returned repair payload derives the same current capture
anchors at its literal prefix, without a current accepted oracle premise. -/
theorem insertion_rehangRepair_prefix_capture_anchor (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let remaining := insertionRepairSuffix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∃ middle, ∃ middleProper : ProperEffective current.jungle state.headers middle,
      repairStages current registered state.headers first initial proper = some middle ∧
      repairStages current registered state.headers remaining middle middleProper = some result.overlay ∧
      ∀ head outer key, current.jungle.pre (some head) ≤ current.jungle.pre (some source) →
        current.jungle.pre (some outer) < current.jungle.pre (some head) →
        TransitiveMembers (effectiveHeaders state.headers middle.heads) outer key →
        NaturalMembers current head key →
        TransitiveMembers (effectiveHeaders state.headers middle.heads) outer head := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents success
  rw [same]
  exact insertion_rehangStages_prefix_capture_anchor old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single reducible executed

end LNF.Reducible
