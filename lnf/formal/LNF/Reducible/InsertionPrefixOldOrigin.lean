module

public import LNF.Reducible.InsertionOldReturns
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.ClearFamilies
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
Old origins and exact earlier-family frames for insertion's actual prefix.
The invariant is proved from clearing and preserved by real captures; the
literal successful whole repair supplies the prefix and suffix executions.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Every current earlier-family member has an unaffected OLD origin.
This is a mathematical invariant, never a requested collector output. -/
@[expose] def EarlierFamiliesOldOrigin (current : CollapseInputs V) (state : MaintainedState V)
    (headers : V → Option V) (overlay : Overlay V) (source : V) (affected : List V) : Prop :=
  ∀ outer v, current.jungle.pre (some outer) ≤ current.jungle.pre (some source) →
    TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
      outer ∉ affected ∧ TransitiveMembers state.headers outer v

/-- An actual later-than-source capture preserves OLD origins of all
earlier families, including inherited members of every captured group. -/
theorem repair_collect_earlier_old_origin (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective current.jungle headers overlay) (source target : V) (affected : List V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (origins : EarlierFamiliesOldOrigin current state headers overlay source affected)
    (returned : OldReturnLinks current current headers overlay) (head : V)
    (later : current.jungle.pre (some source) < current.jungle.pre (some head)) {body : List V}
    (collected : collectValidate (repairCollection current headers overlay proper head) = some body) :
    EarlierFamiliesOldOrigin current state headers (writeBody overlay head body) source affected := by
  intro outer v earlier member
  have oldStrict := properEffective_strict current.jungle headers overlay proper
  have nextProper := dynamic_collect_preserves_proper current registered headers overlay proper head collected
  have newStrict := properEffective_strict current.jungle headers (writeBody overlay head body) nextProper
  have writes := writeBody_effective_headers headers overlay head body
  have gained := body_write_all_members_gain current.jungle _ _ head body writes oldStrict newStrict outer v member
  rcases gained with previous | ⟨anchor, key, included, group⟩
  · exact origins outer v earlier previous
  · have parent : TransitiveMembers (effectiveHeaders headers overlay.heads) outer head := by
      rcases anchor with same | parent
      · subst outer
        omega
      · exact parent
    have oldParent := origins outer head earlier parent
    have captured := repair_collected_natural current valid registered headers overlay proper head collected included
    have natural : NaturalMembers current head v := by
      rcases group with same | inherited
      · exact same ▸ captured
      · exact natural_members_nested current captured
          (transitive_members_natural_of_links current _ returned inherited)
    exact ⟨oldParent.1, old_family_source_excluding_member old current oldValid oldRegistered oldUnique
      state forest source target single outer head v later (by omega) oldParent.2 natural⟩

/-- Every actual successful sequence of later-ranked repair stages retains
the earlier-family OLD-origin invariant. The real collection and inherited
return witnesses supply the induction; no completed family is an input. -/
theorem repairStages_earlier_old_origin (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective current.jungle headers overlay) (source target : V) (affected : List V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (origins : EarlierFamiliesOldOrigin current state headers overlay source affected)
    (returned : OldReturnLinks current current headers overlay)
    (later : ∀ head, head ∈ candidates → current.jungle.pre (some source) < current.jungle.pre (some head))
    {result : Overlay V}
    (success : repairStages current registered headers candidates overlay proper = some result) :
    EarlierFamiliesOldOrigin current state headers result source affected := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact origins
  | cons head rest ih =>
    have headLater := later head (List.mem_cons_self ..)
    have tailLater : ∀ h, h ∈ rest → current.jungle.pre (some source) < current.jungle.pre (some h) :=
      fun h member => later h (List.mem_cons_of_mem _ member)
    by_cases seeded : current.vertices.any (repairSeeds current headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection current headers overlay proper head) with
      | none =>
        rw [repairStages_rejected current registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper current registered headers overlay proper head collected
        have nextOrigins := repair_collect_earlier_old_origin old current oldValid valid oldRegistered oldUnique
          registered state forest headers overlay proper source target affected single origins returned head headLater collected
        have nextReturned := deletion_collect_old_return_links current current valid registered headers overlay proper
          returned (fun _ _ edge => edge) head collected
        have continued : repairStages current registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected current registered headers head rest overlay proper seeded body collected] at success
        exact ih _ nextProper nextOrigins nextReturned tailLater continued
    · have continued : repairStages current registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper origins returned tailLater continued

/-- The actual whole stage result derives an executed prefix whose EVERY
earlier family is EXACTLY its computed clearing family. The reverse inclusion
uses proved OLD origins and clearing's unaffected-family equivalence; the
forward inclusion uses actual prefix retention. No HU or supplied mid-map. -/
theorem insertion_rehangStages_prefix_earlier_frame (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) {result : Overlay V}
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
      EarlierFamiliesOldOrigin current state state.headers middle source affected ∧
      ∀ outer v, current.jungle.pre (some outer) ≤ current.jungle.pre (some source) →
        (TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v ↔
          TransitiveMembers (effectiveHeaders state.headers middle.heads) outer v) := by
  dsimp only
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
  have certificate := insertion_rehangStages_prefix_complete old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success
  dsimp only [InsertionPrefixCertificate] at certificate
  obtain ⟨middle, middleProper, executed, continued, _, kept, _⟩ := certificate
  have initialOrigins : EarlierFamiliesOldOrigin current state state.headers initial source affected := by
    intro outer v _ member
    exact (maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle
      moved region parents outer v).mp member
  have initialReturns := insertion_clearing_current_return_links old current oldValid oldRegistered oldUnique state forest
    moved region parents (single_insertion_edge_superset old current source target single)
  have later : ∀ head, head ∈ first → current.jungle.pre (some source) < current.jungle.pre (some head) := by
    intro head member
    exact ((insertionRepairPrefix_mem old.jungle current.jungle state.headers strict state.types old.vertices moved
      oldRegistered oldUnique source head).mp member).2
  have finalOrigins := repairStages_earlier_old_origin old current oldValid valid oldRegistered oldUnique registered
    state forest state.headers first initial proper source target affected single initialOrigins initialReturns later executed
  refine ⟨middle, middleProper, executed, continued, finalOrigins, ?_⟩
  intro outer v earlier
  exact ⟨kept outer v, fun member =>
    (maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle
      moved region parents outer v).mpr (finalOrigins outer v earlier member)⟩

/-- The returned literal repair payload derives the same actual prefix
OLD origins and exact earlier-family frame, through actual stage execution. -/
theorem insertion_rehangRepair_prefix_earlier_frame (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) {result : RepairResult V}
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
      EarlierFamiliesOldOrigin current state state.headers middle source affected ∧
      ∀ outer v, current.jungle.pre (some outer) ≤ current.jungle.pre (some source) →
        (TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v ↔
          TransitiveMembers (effectiveHeaders state.headers middle.heads) outer v) := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents success
  rw [same]
  exact insertion_rehangStages_prefix_earlier_frame old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single executed

end LNF.Reducible
