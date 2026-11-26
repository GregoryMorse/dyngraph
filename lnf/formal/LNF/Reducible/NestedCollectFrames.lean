module

public import LNF.Reducible.CaptureFamilies
import LNF.Reducible.LiftReadFrames
import LNF.Reducible.FinalQuery

public section

/-! Exact nested collector transport after a completed earlier-preorder write.
Raw reads at a successful popped target must originate inside the queried
subtree. This derives the required lift frame and covers failure by symmetry. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Validation before exclusions forces every raw predecessor of a popped target into the header subtree. -/
theorem repair_collect_raw_source_subtree (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    {body : List V} (success : collectValidate (repairCollection I headers overlay proper head) = some body)
    (v : V) (included : v ∈ body) (w : V) (raw : rawCandidate (repairCollection I headers overlay proper head) w v = true) :
    I.jungle.Anc head w := by
  have allowed := ((collect_success (repairCollection I headers overlay proper head) registered body).mp success).2.2 v included w raw
  have interval : intervalAncestor I.jungle head (findLoopHeadOverlay I.jungle headers overlay.heads
      (properEffective_strict I.jungle headers overlay proper) w head) := by
    simpa only [repairCollection, dynamicCollection, decide_eq_true_eq] using allowed
  exact (findLoopHead_subtree_iff I.jungle (effectiveHeaders headers overlay.heads)
    (properEffective_strict I.jungle headers overlay proper) (fun v p edge => (proper v p edge).1) w head).mp
      ((ancestor_iff_interval I.jungle head _).mpr interval)

/-- Success at one proper overlay derives every lift agreement needed by the receiving collector. -/
theorem repair_collect_subtree_success_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (left right : Overlay V)
    (leftProper : ProperEffective I.jungle headers left) (rightProper : ProperEffective I.jungle headers right) (head : V)
    (seeds : repairSeeds I headers left leftProper head = repairSeeds I headers right rightProper head)
    (headed : ∀ key, effectiveHeaders headers left.heads key = some head ↔ effectiveHeaders headers right.heads key = some head)
    (queries : ∀ w, I.jungle.Anc head w →
      findLoopHeadOverlay I.jungle headers left.heads (properEffective_strict I.jungle headers left leftProper) w head =
      findLoopHeadOverlay I.jungle headers right.heads (properEffective_strict I.jungle headers right rightProper) w head)
    {body : List V} (success : collectValidate (repairCollection I headers left leftProper head) = some body) :
    collectValidate (repairCollection I headers right rightProper head) = some body := by
  apply collect_success_lift_read_frame (repairCollection I headers left leftProper head)
    (repairCollection I headers right rightProper head) registered rfl rfl rfl rfl rfl seeds headed success
  intro v included w raw
  exact queries w (repair_collect_raw_source_subtree I registered headers left leftProper head success v included w raw)

/-- Subtree-only query and direct-header guard agreement suffice for the exact result, including abort. -/
theorem repair_collect_subtree_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (left right : Overlay V)
    (leftProper : ProperEffective I.jungle headers left) (rightProper : ProperEffective I.jungle headers right) (head : V)
    (seeds : repairSeeds I headers left leftProper head = repairSeeds I headers right rightProper head)
    (headed : ∀ key, effectiveHeaders headers left.heads key = some head ↔ effectiveHeaders headers right.heads key = some head)
    (queries : ∀ w, I.jungle.Anc head w →
      findLoopHeadOverlay I.jungle headers left.heads (properEffective_strict I.jungle headers left leftProper) w head =
      findLoopHeadOverlay I.jungle headers right.heads (properEffective_strict I.jungle headers right rightProper) w head) :
    collectValidate (repairCollection I headers left leftProper head) =
      collectValidate (repairCollection I headers right rightProper head) := by
  cases leftRun : collectValidate (repairCollection I headers left leftProper head) with
  | some body =>
    exact (repair_collect_subtree_success_frame I registered headers left right leftProper rightProper head seeds headed queries leftRun).symm
  | none =>
    cases rightRun : collectValidate (repairCollection I headers right rightProper head) with
    | none => rfl
    | some body =>
      have impossible := repair_collect_subtree_success_frame I registered headers right left rightProper leftProper head seeds.symm
        (fun key => (headed key).symm) (fun w below => (queries w below).symm) rightRun
      rw [leftRun] at impossible
      contradiction

/-- An earlier completed capture preserves a later nested collector's exact body list and abort verdict. -/
theorem dynamic_collect_earlier_collect_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head other : V)
    {body : List V} (collected : collectValidate (repairCollection I headers overlay proper other) = some body)
    (earlier : I.jungle.pre (some other) < I.jungle.pre (some head)) :
    collectValidate (repairCollection I headers overlay proper head) =
      collectValidate (repairCollection I headers (writeBody overlay other body)
        (dynamic_collect_preserves_proper I registered headers overlay proper other collected) head) := by
  apply repair_collect_subtree_frame I registered headers overlay (writeBody overlay other body) proper
    (dynamic_collect_preserves_proper I registered headers overlay proper other collected) head
  · exact dynamic_collect_earlier_seeds_frame I registered headers overlay proper head other collected earlier
  · exact dynamic_collect_earlier_head_test I registered headers overlay proper head other collected earlier
  · intro w below
    exact (dynamic_collect_later_query_frame I registered headers overlay proper head other collected (Nat.le_of_lt earlier) w below).symm

end LNF.Reducible
