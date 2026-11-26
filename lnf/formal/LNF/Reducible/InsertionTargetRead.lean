module

public import LNF.Reducible.InsertionTargetGeometry
import LNF.Reducible.CommitHeaders
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
The literal post-repair TREE enclosing phase (paper lines 877--882).
The source-headed target-read branch is derived from primitive graph facts
and the actual whole repair. Earlier enclosing reconstruction remains open.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The paper's post-repair overlay read, literal climb and two positive
guards, followed by the existing real singleton-seeded collector/write.
This is the forest phase only; commit/types and the preceding guards are
separate caller obligations. No desired forest is an executable input. -/
@[expose] def insertionEnclosingStages (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (source target : V) : Option (Overlay V) :=
  match effectiveHeaders headers overlay.heads target with
  | none => some overlay
  | some head =>
    let key := findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) source head
    if key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head then
      match collectValidate (dynamicCollection I headers overlay proper head (fun v => decide (v = key))) with
      | none => none
      | some body => some (writeBody overlay head body)
    else some overlay

/-- Literal absent-target execution performs no enclosing capture. -/
theorem insertionEnclosingStages_none (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (source target : V)
    (read : effectiveHeaders headers overlay.heads target = none) :
    insertionEnclosingStages I headers overlay proper source target = some overlay := by
  rw [insertionEnclosingStages, read]

/-- Either literal guard exclusion returns the actual overlay unchanged. -/
theorem insertionEnclosingStages_guarded (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (source target head : V)
    (read : effectiveHeaders headers overlay.heads target = some head) :
    let key := findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) source head
    (key = head ∨ effectiveHeaders headers overlay.heads key = some head) →
      insertionEnclosingStages I headers overlay proper source target = some overlay := by
  dsimp only
  intro skipped
  rw [insertionEnclosingStages, read]
  dsimp only
  rw [if_neg]
  exact skipped.elim (fun same guards => guards.1 same) (fun headed guards => guards.2 headed)

/-- A source-headed target read derives the first guard exclusion from
the real climb; no caller supplies a stopped-query certificate. -/
theorem insertionEnclosingStages_at_source (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (source target : V)
    (read : effectiveHeaders headers overlay.heads target = some source) :
    insertionEnclosingStages I headers overlay proper source target = some overlay := by
  apply insertionEnclosingStages_guarded I headers overlay proper source target source read
  left
  exact findLoopHead_at_own_header I.jungle _ _ (fun v p edge => (proper v p edge).1) source

/-- The positive guarded branch uses the existing actual collector result. -/
theorem insertionEnclosingStages_collected (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (source target head : V)
    (read : effectiveHeaders headers overlay.heads target = some head)
    (guarded : let key := findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) source head
      key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head) {body : List V}
    (collected : collectValidate (dynamicCollection I headers overlay proper head
      (fun v => decide (v = findLoopHeadOverlay I.jungle headers overlay.heads
        (properEffective_strict I.jungle headers overlay proper) source head))) = some body) :
    insertionEnclosingStages I headers overlay proper source target = some (writeBody overlay head body) := by
  rw [insertionEnclosingStages, read]
  dsimp only
  rw [if_pos guarded, collected]

/-- A literal guarded collector rejection propagates before commit. -/
theorem insertionEnclosingStages_rejected (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (source target head : V)
    (read : effectiveHeaders headers overlay.heads target = some head)
    (guarded : let key := findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) source head
      key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head)
    (rejected : collectValidate (dynamicCollection I headers overlay proper head
      (fun v => decide (v = findLoopHeadOverlay I.jungle headers overlay.heads
        (properEffective_strict I.jungle headers overlay proper) source head))) = none) :
    insertionEnclosingStages I headers overlay proper source target = none := by
  rw [insertionEnclosingStages, read]
  dsimp only
  rw [if_pos guarded, rejected]

/-- The actual returned overlay is proper before commit. This merely
transports the previously proved real committed geometry through the
actual commit-header identity; it assumes no current oracle or R1 map. -/
theorem rehangRepair_returned_proper (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    ProperEffective current.jungle state.headers result.overlay := by
  have geometry := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered
    state forest moved region parents success (fun h => current.edge h h)).1
  have same := rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest moved region parents success
    (fun h => current.edge h h)
  intro v head link
  apply geometry v head
  rwa [same]

/-- The actual pre-commit target read is source EXACTLY when target has
a current inside-source return. Full source-family exactness and the
immediate TREE parent derive this literal read, not an oracle premise. -/
theorem insertion_rehangRepair_target_source_iff (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    effectiveHeaders state.headers result.overlay.heads target = some source ↔ NaturalMembers current source target := by
  have proper := rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents success
  have family := insertion_rehangRepair_source_members_exact old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single hu success target
  rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents success (fun h => current.edge h h)] at family
  exact (real_tree_family_direct_iff current.jungle _ proper adopted).symm.trans family

/-- Every actual non-source target header is a strictly earlier ancestor
and a true current natural header for BOTH source and target. This does not
assert completeness of that earlier family or its actual source link. -/
theorem insertion_rehangRepair_target_earlier_natural (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result)
    (head : V) (read : effectiveHeaders state.headers result.overlay.heads target = some head) (different : head ≠ source) :
    current.jungle.Anc head source ∧ current.jungle.pre (some head) < current.jungle.pre (some source) ∧
      NaturalMembers current head source ∧ NaturalMembers current head target := by
  have proper := rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents success
  have good := proper target head read
  have above := real_tree_proper_ancestor_parent current.jungle adopted good.1 good.2
  have returned := insertion_rehangRepair_current_return_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents (single_insertion_edge_superset old current source target single) success
  have targetNatural : NaturalMembers current head target := returned target head read
  have edge : current.edge source target = true := by rw [single source target, if_pos ⟨rfl, rfl⟩]
  have sourceNatural := hu_natural_real_predecessor current valid hu (Ne.symm different) edge targetNatural
  exact ⟨above, proper_ancestor_pre_lt above different, sourceNatural, targetNatural⟩

/-- When target returns inside source's current subtree, the actual whole
repair DERIVES its source target read and literal climb guard. Its actual
post-repair enclosing phase accepts with the identical overlay, before
commit. No successful extension or wanted output forest is supplied. -/
theorem insertion_rehangRepair_source_extension_skipped (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result)
    (natural : NaturalMembers current source target) :
    let proper := rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents success
    insertionEnclosingStages current state.headers result.overlay proper source target = some result.overlay := by
  dsimp only
  exact insertionEnclosingStages_at_source current state.headers result.overlay _ source target
    ((insertion_rehangRepair_target_source_iff old current oldValid valid oldRegistered oldUnique registered
      state forest moved source target adopted subtree parents single hu success).mpr natural)

/-- Primitive current HU and an inside-source target return yield ACTUAL
successful whole repair and literal enclosing-phase executions. The
committed source and all later families remain exact after that no-op
phase. Earlier-family R1 and the complete insertion caller stay separate. -/
theorem insertion_rehangRepair_hu_source_extension (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) (natural : NaturalMembers current source target) :
    ∃ result, rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result ∧
      ∃ proper : ProperEffective current.jungle state.headers result.overlay,
        insertionEnclosingStages current state.headers result.overlay proper source target = some result.overlay ∧
        ∀ head v, current.jungle.pre (some source) ≤ current.jungle.pre (some head) →
          (TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers head v ↔
            NaturalMembers current head v) := by
  obtain ⟨result, success, families⟩ := insertion_rehangRepair_hu_source_complete old current oldValid valid
    oldRegistered oldUnique registered state forest moved source target adopted subtree parents single hu
  refine ⟨result, success, rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents success, ?_, families⟩
  exact insertion_rehangRepair_source_extension_skipped old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single hu success natural


/-- Any actual whole repair derives its literal prefix and suffix runs,
and proves that this prefix retains the computed clearing's target read.
No caller supplies intermediate success, a rank bound or a target header. -/
theorem insertion_rehangRepair_prefix_target_frame (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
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
      effectiveHeaders state.headers middle.heads target = effectiveHeaders state.headers initial.heads target := by
  dsimp only
  have certificate := insertion_rehangRepair_prefix_complete old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single success
  dsimp only [InsertionPrefixCertificate] at certificate
  obtain ⟨middle, middleProper, executed, continued, _, _, _, _, _, _⟩ := certificate
  refine ⟨middle, middleProper, executed, continued, ?_⟩
  exact insertion_prefix_target_frame current valid registered old.jungle state.headers
    (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved oldRegistered oldUnique
    source target adopted _ _ executed

end LNF.Reducible
