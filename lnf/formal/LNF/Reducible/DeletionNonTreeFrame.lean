module

import LNF.Reducible.DeletionFixedDriver
import LNF.Reducible.DeletionSameHeadRelease
import LNF.Reducible.DeletionAscentFrames
public import LNF.Reducible.DeletionNonTreeDriver

public section

/-! Locality of change for the fixed-jungle (non-tree-edge) deletion branches
(`prop:local`), symmetric to `InsertionNonTreeFrame.lean`: every vertex
outside an explicit touched set keeps both its header and its type.
`executeSourceDeletionMaintainedFixedNormal`'s headers come from the same
ascent/release pipeline `deletionAscentReleaseRun_unvisited_header_frame`
already characterizes, whichever of its two release branches (the same-head
shortcut or the general release) actually runs; its types come from
`applyDeletionDissolutionFromScan`, touching only the candidate header. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- `applyDeletionDissolutionFromScan`'s commit is definitionally local: it
only ever demotes `head` itself. -/
theorem applyDeletionDissolutionFromScan_type_frame (I : CollapseInputs V) (head : V)
    (state : MaintainedState V) (scan : List V) (v : V) (notHead : v ≠ head) :
    (applyDeletionDissolutionFromScan I head state scan).types v = state.types v := by
  unfold applyDeletionDissolutionFromScan
  split
  · exact demoteHeader_type_frame state head v (I.edge head head) notHead
  · rfl

/-- **prop:local, non-tree-edge deletions, the back/cross branch.** There is
an explicit touched set outside of which the header is unchanged, and the
type is unchanged everywhere off the candidate `head` itself. -/
theorem executeSourceDeletionMaintainedFixedNormal_frame (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (head : V) (state : MaintainedState V) (remaining : List V)
    (proper : ∀ v p, state.headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head) :
    (∀ v, v ≠ head →
        (executeSourceDeletionMaintainedFixedNormal I valid registered head state remaining proper guarded).types v
          = state.types v) ∧
      ∃ touched : V → Prop, ∀ v, ¬ touched v →
        (executeSourceDeletionMaintainedFixedNormal I valid registered head state remaining proper guarded).headers v
          = state.headers v := by
  unfold executeSourceDeletionMaintainedFixedNormal
  refine ⟨fun v notHead => applyDeletionDissolutionFromScan_type_frame I head state _ v notHead, ?_⟩
  let strict := deletionAscent_initial_strict I.jungle state.headers proper
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  let initial := initializeDeletionSweep I query head head state.headers [] remaining
  let shape := initializeDeletionAscent_shape I query head state.headers remaining proper guarded
  let ascent := executeDeletionAscent I registered query head head initial shape
  let releaseShape := executeDeletionAscent_release_shape I registered query head head initial shape
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run I registered query head head initial shape
  by_cases same : ascent.destination = some head
  · have retained : ascent.state = initial := by
      exact deletionAscentRun_same_head_state shape run same
    have frame : (deletionReleaseStateOfSweep ascent.state).headers = state.headers := by rw [retained]; rfl
    obtain ⟨trace, release, _, _⟩ := executeDeletionReleaseSameHead_run I valid state.headers strict
      (fun v p link => (proper v p link).1) head ascent.state.body (deletionReleaseStateOfSweep ascent.state) frame releaseShape
    rw [← same] at release
    refine ⟨fun v => v ∈ ascent.state.body ++ trace, fun v outside => ?_⟩
    have result := deletionAscentReleaseRun_unvisited_header_frame run release v outside
    dsimp only
    rw [dif_pos same]
    rw [result]
    rfl
  · obtain ⟨trace, release, _⟩ := executeDeletionRelease_run I registered query head ascent.destination ascent.state.body
      (executeDeletionAscent_release_destination I registered query head head initial shape) same
      (deletionReleaseStateOfSweep ascent.state) releaseShape
    refine ⟨fun v => v ∈ ascent.state.body ++ trace, fun v outside => ?_⟩
    have result := deletionAscentReleaseRun_unvisited_header_frame run release v outside
    dsimp only
    rw [dif_neg same]
    exact result

/-- The self-edge deletion branch (`removeSelf`): headers are completely
untouched, and type moves only at the vertex itself. -/
theorem removeSelf_frame (state : MaintainedState V) (h v : V) (notv : v ≠ h) :
    (removeSelf state h).headers v = state.headers v ∧ (removeSelf state h).types v = state.types v := by
  unfold removeSelf
  split
  · exact ⟨congrFun (setLoopType_header_frame state h .nonheader) v, setLoopType_type_frame state h v .nonheader notv⟩
  · exact ⟨rfl, rfl⟩

theorem maintainSelfEdge_false_frame (state : MaintainedState V) (x v : V) (notv : v ≠ x) :
    (maintainSelfEdge state x false).headers v = state.headers v ∧
      (maintainSelfEdge state x false).types v = state.types v := by
  unfold maintainSelfEdge
  exact removeSelf_frame state x v notv

/-- `executeSourceDeletionMaintainedFixed`'s back/cross dispatch: a literal
no-op, or exactly the normal branch's frame, with its one touched set
covering both the header and the type (`head` itself joins the type's
part of the set). -/
theorem executeSourceDeletionMaintainedFixed_frame (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target) :
    ∃ touched : V → Prop, ∀ v, ¬ touched v →
      (executeSourceDeletionMaintainedFixed I valid registered unique state invariant strict source target
        backCross edge crossGeometry outside notTree).headers v = state.headers v ∧
      (executeSourceDeletionMaintainedFixed I valid registered unique state invariant strict source target
        backCross edge crossGeometry outside notTree).types v = state.types v := by
  unfold executeSourceDeletionMaintainedFixed
  split
  · rename_i selected
    exact ⟨fun _ => False, fun v _ => ⟨rfl, rfl⟩⟩
  · rename_i head remaining selected
    obtain ⟨typeFrame, touched, headerFrame⟩ := executeSourceDeletionMaintainedFixedNormal_frame
      (withBackEdge I source target false) (withEdge_remove_non_tree_valid I valid source target notTree) registered head
      state remaining (maintainedDeletion_proper I registered unique state invariant.1)
      (maintainedDeletion_selected_guard I valid registered unique state invariant.1 strict source target backCross edge
        crossGeometry outside head remaining selected)
    refine ⟨fun v => touched v ∨ v = head, fun v notv => ?_⟩
    have notTouched : ¬ touched v := fun h => notv (Or.inl h)
    have notHead : v ≠ head := fun h => notv (Or.inr h)
    exact ⟨headerFrame v notTouched, typeFrame v notHead⟩

/-- **prop:local, non-tree-edge deletions, assembled.** Every fixed-jungle
deletion branch (self, forward, back/cross) touches at most an explicit
finite set, outside of which both the header and the type are exactly as
before. -/
theorem executeSourceDeletionMaintainedNonTree_frame (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (source target : V) (edge : I.edge source target = true) (notTree : ¬ I.jungle.realTreeEdge source target) :
    ∃ touched : V → Prop, ∀ v, ¬ touched v →
      let final := executeSourceDeletionMaintainedNonTree I valid registered unique state invariant source target
        edge notTree
      final.headers v = state.headers v ∧ final.types v = state.types v := by
  unfold executeSourceDeletionMaintainedNonTree
  split
  · rename_i same
    refine ⟨fun v => v = source, fun v notv => ?_⟩
    exact maintainSelfEdge_false_frame state source v notv
  · split
    · refine ⟨fun _ => False, fun v _ => ?_⟩
      exact ⟨rfl, rfl⟩
    · rename_i same forward
      obtain ⟨touched, frame⟩ := executeSourceDeletionMaintainedFixed_frame I valid registered unique
        state invariant (maintained_strict_headers I registered unique state invariant.1) source target
        (sourceDeletionCross I.jungle source target) edge (sourceDeletionCross_geometry I.jungle source target)
        (sourceDeletionCore_outside I.jungle source target same notTree forward) notTree
      exact ⟨touched, frame⟩

end LNF.Reducible
