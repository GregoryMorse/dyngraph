module

public import LNF.Reducible.InsertionSourceLoopInvariant

public section

/-!
Actual inside-return frames for one erased ordinary pair. The erased jungle
need not satisfy D1. First/last inserted-pair decomposition of the actual walk
supplies returns ending at source or starting at target in the same region.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Every actual current inside walk is a walk in erased inside edges plus
the one updated pair. Region endpoints of the pair are not assumed; each
actual unchanged step retains its original inside-region witnesses. -/
theorem insertion_inside_walk_erased_or_pair (I : CollapseInputs V)
    (source target : V) (region : V → Prop) {a b : V}
    (walk : Reach (inside (fun x y => I.edge x y = true) region) a b) :
    Reach (insertEdge (inside (fun x y => (withBackEdge I source target false).edge x y = true) region)
      source target) a b := by
  apply reach_mono _ walk
  intro x y step
  by_cases updated : x = source ∧ y = target
  · exact Or.inr updated
  · apply Or.inl
    refine ⟨step.1, step.2.1, ?_⟩
    change (if x = source ∧ y = target then false else I.edge x y) = true
    rw [if_neg updated]
    exact step.2.2

/-- A real return to source has an actual erased-edge prefix reaching
source before the first traversal of its outgoing updated pair. -/
theorem insertion_inside_return_to_source_erased (I : CollapseInputs V)
    (source target : V) (region : V → Prop) {v : V}
    (walk : Reach (inside (fun x y => I.edge x y = true) region) v source) :
    Reach (inside (fun x y => (withBackEdge I source target false).edge x y = true) region) v source := by
  have expanded := insertion_inside_walk_erased_or_pair I source target region walk
  rcases reach_insert_decomposition.mp expanded with unchanged | ⟨before, _⟩
  · exact unchanged
  · exact before

/-- A real return from target has an actual erased-edge suffix starting
at target after the last traversal of the incoming updated pair. -/
theorem insertion_inside_return_from_target_erased (I : CollapseInputs V)
    (source target : V) (region : V → Prop) {head : V}
    (walk : Reach (inside (fun x y => I.edge x y = true) region) target head) :
    Reach (inside (fun x y => (withBackEdge I source target false).edge x y = true) region) target head := by
  have expanded := insertion_inside_walk_erased_or_pair I source target region walk
  rcases reach_insert_decomposition.mp expanded with unchanged | ⟨_, after⟩
  · exact unchanged
  · exact after

/-- Source's natural family is invariant under erasure of its outgoing
pair in the SAME actual current jungle, regardless of erased-input D1/HU. -/
theorem insertion_source_natural_erased_iff (I : CollapseInputs V) (source target v : V) :
    NaturalMembers I source v ↔ NaturalMembers (withBackEdge I source target false) source v := by
  constructor
  · intro natural
    exact ⟨natural.1, natural.2.1,
      insertion_inside_return_to_source_erased I source target (I.jungle.Anc source) natural.2.2⟩
  · intro natural
    exact ⟨natural.1, natural.2.1, reach_mono
      (fun x y step => ⟨step.1, step.2.1, erased_edge_current I source target x y step.2.2⟩) natural.2.2⟩

/-- Target's membership in EVERY current natural family is invariant under
erasure of the incoming pair in the SAME jungle. No oracle is supplied. -/
theorem insertion_target_natural_erased_iff (I : CollapseInputs V) (source target head : V) :
    NaturalMembers I head target ↔ NaturalMembers (withBackEdge I source target false) head target := by
  constructor
  · intro natural
    exact ⟨natural.1, natural.2.1,
      insertion_inside_return_from_target_erased I source target (I.jungle.Anc head) natural.2.2⟩
  · intro natural
    exact ⟨natural.1, natural.2.1, reach_mono
      (fun x y step => ⟨step.1, step.2.1, erased_edge_current I source target x y step.2.2⟩) natural.2.2⟩

end LNF.Reducible
