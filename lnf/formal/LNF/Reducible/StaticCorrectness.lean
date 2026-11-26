module

public import LNF.Reducible.Completeness
import LNF.Reducible.Types

public section

/-! Audited static correctness bundle. This packages the proved consequences
of the actual total program; none is an assumption of its execution.
Dynamic maintenance and Python/oracle refinement are separate jobs. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

theorem collapse_member_subtree (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state)
    {h v : V} (member : TransitiveMembers state.headers h v) : I.jungle.Anc h v := by
  have links := (collapse_stage_invariant I registered unique success).links
  induction member with
  | direct edge => exact (links _ _ edge).1
  | inner _ edge ih => exact ancestor_trans ih (links _ _ edge).1

theorem collapse_member_interval (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state)
    {h v : V} (member : TransitiveMembers state.headers h v) :
    I.jungle.pre (some h) < I.jungle.pre (some v) ∧ I.jungle.post (some v) < I.jungle.post (some h) := by
  have ancestor := collapse_member_subtree I registered unique success member
  have strict := transitive_members_strict I.jungle state.headers
    (collapse_header_strict I registered unique success) member
  have different : h ≠ v := by
    intro same
    rw [same] at strict
    exact Nat.lt_irrefl _ strict
  exact (proper_ancestor_interval I.jungle different).mp ancestor

structure StaticResultExact (I : CollapseInputs V) (state : CollapseState V) : Prop where
  partition : ∀ v, state.owner (state.owner v) = state.owner v
  groups : ∀ v, I.jungle.Anc (state.owner v) v
  entries : ∀ w v, I.edge w v = true → state.owner w ≠ state.owner v → v = state.owner v
  direct : ∀ h v, v ∈ state.bodies h ↔ state.headers v = some h
  first : ∀ v h, state.headers v = some h →
    FirstCaptureWitness I (reversePreorder I) initialState state v h
  types : ∀ h, state.types h =
    if (state.bodies h).isEmpty then (if I.edge h h then .self else .nonheader) else .reducible
  selfEmpty : ∀ h, state.types h = .self → state.bodies h = [] ∧
    ∀ v, ¬ TransitiveMembers state.headers h v
  dominance : ∀ h v, TransitiveMembers state.headers h v →
    Dominates (collapseGraph I) none (some h) (some v)
  laminar : ∀ h k, h ≠ k →
    ProperSubset (TransitiveMembers state.headers h) (TransitiveMembers state.headers k) ∨
    ProperSubset (TransitiveMembers state.headers k) (TransitiveMembers state.headers h) ∨
    Disjoint (TransitiveMembers state.headers h) (TransitiveMembers state.headers k)
  forest : (∀ a b v, HeaderEdge state.headers a v → HeaderEdge state.headers b v → a = b) ∧
    (∀ p v, HeaderEdge state.headers p v → ¬ Reach (HeaderEdge state.headers) v p)

theorem static_result_exact (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state) :
    StaticResultExact I state := by
  have structureInv := collapse_stage_invariant I registered unique success
  have entries := collapse_entry_invariant I registered unique success
  exact ⟨structureInv.partition, structureInv.subtree, entries.entries,
    collapse_direct_members_exact I registered unique success,
    collapse_parent_first_capture I registered unique success,
    collapse_types_exact I registered unique success,
    collapse_self_members_empty I registered unique success,
    fun _ _ member => collapse_header_dominance I registered unique success member,
    collapse_laminar I registered unique success,
    collapse_header_forest I registered unique success⟩

/-- Exact static acceptance/rejection and complete mathematical output semantics. -/
theorem static_collapse_correct (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup) :
    (JReducible I ↔ HUreducible (collapseGraph I) none) ∧
    (collapse I = none ↔ ¬ HUreducible (collapseGraph I) none) ∧
    ∀ state, collapse I = some state → StaticResultExact I state :=
  ⟨j_reducible_iff_augmented_hu I valid registered unique,
   collapse_rejection_iff_not_hu I valid registered unique,
   fun _ success => static_result_exact I registered unique success⟩

end LNF.Reducible