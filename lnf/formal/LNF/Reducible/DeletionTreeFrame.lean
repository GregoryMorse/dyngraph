module

public import LNF.Reducible.DeletionReportedDriver
import LNF.Reducible.DeletionNonTreeFrame

public section

/-! Locality of change for the TREE-edge deletion branch (`prop:local`,
part (ii)), symmetric to `InsertionTreeFrame.lean`/`InsertionLocalityAssembled.lean`.
The forward sub-branch (`executeSourceDeletionRepairedForward`) already has a
literal equation to `commitOverlay`'s own commit
(`executeSourceDeletionRepairedForward_eq`), so its locality is immediate from
`commitOverlay`'s two frame facts. The other sub-branch
(`executeSourceDeletionMaintainedRepairAwareSeparated`) dispatches to the
already-framed `executeSourceDeletionMaintainedFixedNormal`, after its own
early guards (mirroring `removeSelf`/`maintainSelfEdge`). Composing both
with `commitOverlay`'s frame on the shared first commit, then with the
already-proved non-tree frame across the top-level dispatch, gives one
theorem covering every accepted deletion, tree or non-tree. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- The post-repair early guards (`executeDeletionPostRepairEarlyGuards`):
either the self-edge branch (mirroring `maintainSelfEdge_false_frame`), or a
literal no-op. -/
theorem executeDeletionPostRepairEarlyGuards_frame (J : Jungle V) (state : MaintainedState V)
    (source target : V) (wasForward : Bool) {updated : MaintainedState V}
    (executed : executeDeletionPostRepairEarlyGuards J state source target wasForward = some updated) :
    ∃ touched : V → Prop, ∀ v, ¬ touched v → updated.headers v = state.headers v ∧ updated.types v = state.types v := by
  unfold executeDeletionPostRepairEarlyGuards at executed
  split at executed
  · rename_i same
    refine ⟨fun v => v = source, fun v notv => ?_⟩
    obtain rfl := Option.some.inj executed
    exact maintainSelfEdge_false_frame state source v notv
  · split at executed
    · obtain rfl := Option.some.inj executed
      exact ⟨fun _ => False, fun v _ => ⟨rfl, rfl⟩⟩
    · split at executed
      · obtain rfl := Option.some.inj executed
        exact ⟨fun _ => False, fun v _ => ⟨rfl, rfl⟩⟩
      · simp at executed

/-- The repair-aware separated-endpoint continuation
(`executeSourceDeletionMaintainedRepairAwareSeparated`): either one of the
post-repair early guards' outcomes, a literal no-op, or the already-framed
`executeSourceDeletionMaintainedFixedNormal`. -/
theorem executeSourceDeletionMaintainedRepairAwareSeparated_frame (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (state : MaintainedState V)
    (proper : ∀ v p, state.headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (source target : V) (wasForward : Bool)
    (separated : source ≠ target ∧ ¬ I.jungle.Anc source target ∧ ¬ I.jungle.Anc target source) :
    ∃ touched : V → Prop, ∀ v, ¬ touched v →
      (executeSourceDeletionMaintainedRepairAwareSeparated I valid registered state proper source target wasForward
          separated).headers v = state.headers v ∧
      (executeSourceDeletionMaintainedRepairAwareSeparated I valid registered state proper source target wasForward
          separated).types v = state.types v := by
  unfold executeSourceDeletionMaintainedRepairAwareSeparated
  let strict := deletionAscent_initial_strict I.jungle state.headers proper
  cases guardCase : executeDeletionPostRepairEarlyGuards I.jungle state source target wasForward with
  | some updated =>
    dsimp only
    exact executeDeletionPostRepairEarlyGuards_frame I.jungle state source target wasForward guardCase
  | none =>
    dsimp only
    split
    · exact ⟨fun _ => False, fun v _ => ⟨rfl, rfl⟩⟩
    · rename_i head remaining selected
      obtain ⟨typeFrame, touched, headerFrame⟩ := executeSourceDeletionMaintainedFixedNormal_frame I valid registered head
        state remaining proper (chooseDeletionHeaderRepairAware_separated_guard I.jungle state.headers strict
          (fun v p link => (proper v p link).1) source target head remaining separated selected).2.2
      refine ⟨fun v => touched v ∨ v = head, fun v notv => ?_⟩
      have notTouched : ¬ touched v := fun h => notv (Or.inl h)
      have notHead : v ≠ head := fun h => notv (Or.inr h)
      exact ⟨headerFrame v notTouched, typeFrame v notHead⟩

/-- The repaired-forward continuation (`executeSourceDeletionRepairedForward`)
literally equals one `commitOverlay` commit (`executeSourceDeletionRepairedForward_eq`),
so its locality is immediate from `commitOverlay`'s own two frame facts. -/
theorem executeSourceDeletionRepairedForward_frame (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (forward : current.jungle.Anc source target)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents
        = some result) :
    ∃ touched : V → Prop, ∀ v, ¬ touched v →
      let final := executeSourceDeletionRepairedForward old current oldValid valid oldRegistered oldUnique registered
        sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree forward
        single success
      final.headers v = state.headers v ∧ final.types v = state.types v := by
  dsimp only
  rw [executeSourceDeletionRepairedForward_eq old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target oldTree targetMoved oldSubtree forward single success]
  refine ⟨fun v => (∃ record, record ∈ result.overlay.records ∧ v ∈ record.2) ∨
      v ∈ result.demotions ∨ recordedHeader result.overlay v, fun v notv => ?_⟩
  rw [not_or, not_or] at notv
  obtain ⟨notBody, notDemoted, notRecorded⟩ := notv
  have notBody' : ∀ record, record ∈ result.overlay.records → v ∉ record.2 :=
    fun record mem inBody => notBody ⟨record, mem, inBody⟩
  refine ⟨commitOverlay_header_frame result.overlay result.demotions _ state v notBody', ?_⟩
  rw [commitOverlay_types_exact, if_neg notDemoted, if_neg notRecorded]

/-- **prop:local, TREE-edge deletions, assembled.** Both current-geometry
continuations touch at most an explicit finite set: the forward case via
`commitOverlay`'s own frame, the non-forward case via that same frame
composed with the already-framed separated-endpoint continuation. -/
theorem executeSourceDeletionRepairedTreeContinuation_frame (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents
        = some result) :
    ∃ touched : V → Prop, ∀ v, ¬ touched v →
      let final := executeSourceDeletionRepairedTreeContinuation old current oldValid valid oldRegistered oldUnique
        registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree
        single success
      final.headers v = state.headers v ∧ final.types v = state.types v := by
  dsimp only
  unfold executeSourceDeletionRepairedTreeContinuation
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have commitTouched : ∃ touched : V → Prop, ∀ v, ¬ touched v →
      committed.headers v = state.headers v ∧ committed.types v = state.types v := by
    refine ⟨fun v => (∃ record, record ∈ result.overlay.records ∧ v ∈ record.2) ∨
        v ∈ result.demotions ∨ recordedHeader result.overlay v, fun v notv => ?_⟩
    rw [not_or, not_or] at notv
    obtain ⟨notBody, notDemoted, notRecorded⟩ := notv
    have notBody' : ∀ record, record ∈ result.overlay.records → v ∉ record.2 :=
      fun record mem inBody => notBody ⟨record, mem, inBody⟩
    refine ⟨commitOverlay_header_frame result.overlay result.demotions _ state v notBody', ?_⟩
    rw [commitOverlay_types_exact, if_neg notDemoted, if_neg notRecorded]
  obtain ⟨touched1, frame1⟩ := commitTouched
  split
  · rename_i inside
    obtain ⟨touched2, frame2⟩ := executeSourceDeletionRepairedForward_frame old current oldValid valid oldRegistered
      oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved
      oldSubtree ((ancestor_iff_interval current.jungle source target).mpr inside) single success
    exact ⟨touched2, frame2⟩
  · rename_i outside
    have different : source ≠ target := by
      intro same
      subst target
      exact real_tree_irreflexive old.jungle source oldTree
    have notForward : ¬ current.jungle.Anc source target :=
      fun ancestor => outside ((ancestor_iff_interval current.jungle source target).mp ancestor)
    have notReverse := deletion_tree_target_not_above_source old.jungle current.jungle source target oldTree
      (fun v => v ∈ moved) region oldSubtree parents
    have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state
      oldInvariant.1 moved region parents success (fun h => current.edge h h)
    obtain ⟨touched2, frame2⟩ := executeSourceDeletionMaintainedRepairAwareSeparated_frame current valid registered
      committed geometry.1 source target (decide (classify old.jungle source target = .forward))
      ⟨different, notForward, notReverse⟩
    refine ⟨fun v => touched1 v ∨ touched2 v, fun v notv => ?_⟩
    rw [not_or] at notv
    obtain ⟨not1, not2⟩ := notv
    have h1 := frame1 v not1
    have h2 := frame2 v not2
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem executeSourceDeletionRepairedTree_frame (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {final : MaintainedState V}
    (executed : executeSourceDeletionRepairedTree old current oldValid valid oldRegistered oldUnique registered
        sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single
        = some final) :
    ∃ touched : V → Prop, ∀ v, ¬ touched v → final.headers v = state.headers v ∧ final.types v = state.types v := by
  unfold executeSourceDeletionRepairedTree at executed
  split at executed
  · rename_i success
    simp at executed
  · rename_i result success
    obtain rfl := Option.some.inj executed
    exact executeSourceDeletionRepairedTreeContinuation_frame old current oldValid valid oldRegistered oldUnique
      registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree
      single success

/-- **prop:local, deletion, fully assembled.** Joining the non-tree-edge
frame (`executeSourceDeletionMaintainedNonTree_frame`) with the tree-edge
frame (`executeSourceDeletionRepairedTree_frame`) across the top-level
dispatch (`executeSourceDeletionReported`): every accepted deletion, tree
or non-tree, touches at most an explicit finite set. -/
theorem executeSourceDeletionReported_frame (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (source target : V) (edge : old.edge source target = true)
    (moved : Option (List V)) (contract : DeletionReportContract old current source target moved)
    {final : MaintainedState V}
    (executed : executeSourceDeletionReported old current oldValid valid oldRegistered oldUnique state oldInvariant
        source target edge moved contract = some final) :
    ∃ touched : V → Prop, ∀ v, ¬ touched v → final.headers v = state.headers v ∧ final.types v = state.types v := by
  have registered : ∀ v, v ∈ current.vertices := by intro v; rw [contract.1]; exact oldRegistered v
  unfold executeSourceDeletionReported at executed
  dsimp only at executed
  split at executed
  · rename_i report
    obtain rfl := Option.some.inj executed
    exact executeSourceDeletionMaintainedNonTree_frame old oldValid oldRegistered oldUnique state oldInvariant source
      target edge (contract.2.2.1 report).1
  · rename_i notNone
    let nodes := moved.getD []
    have report : moved = some nodes := by
      cases moved with
      | none => exact False.elim (notNone rfl)
      | some _ => rfl
    have info := contract.2.2.2 nodes report
    have region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ nodes) := Or.inl ⟨target, info.2.1⟩
    have targetMoved : target ∈ nodes := (info.2.1 target).mpr (ancestor_refl old.jungle target)
    have oldSubtree : ∀ v, v ∈ nodes → old.jungle.Anc target v := fun v member => (info.2.1 v).mp member
    exact executeSourceDeletionRepairedTree_frame old current oldValid valid oldRegistered oldUnique registered
      contract.1 state oldInvariant nodes region info.2.2 source target info.1 targetMoved oldSubtree contract.2.1
      executed

end LNF.Reducible
