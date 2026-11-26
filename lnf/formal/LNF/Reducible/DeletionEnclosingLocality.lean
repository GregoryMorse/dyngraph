module

public import LNF.Reducible.DeletionEnclosingWrites
import LNF.Reducible.Deletion
import LNF.Reducible.Parent

public section

/-! Canonical whole-state locality for non-tree/non-forward deletion. The
current comparison collapse is accepted by old HU and computed internally
in the proof. Every outside vertex keeps its immediate header, and outside
the closed original group (including its head) it also keeps its type.
This is canonical locality; full non-root mutable caller correctness and
the insertion/tree-repair clauses remain separate required obligations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- Equality of all families at ONE target fixes that target's immediate
header in two strict forests. No whole-forest equality is assumed. -/
theorem header_value_ext_of_members (J : Jungle V) (left right : V → Option V)
    (leftStrict : StrictHeaders J left) (rightStrict : StrictHeaders J right) (vertex : V)
    (families : ∀ head, TransitiveMembers left head vertex ↔ TransitiveMembers right head vertex) :
    left vertex = right vertex := by
  have parentBound : ∀ (headers : V → Option V), StrictHeaders J headers → ∀ parent ancestor,
      headers vertex = some parent → TransitiveMembers headers ancestor vertex →
        J.pre (some ancestor) ≤ J.pre (some parent) := by
    intro headers strict parent ancestor link member
    cases member with
    | direct directLink =>
        have same : parent = ancestor := Option.some.inj (link.symm.trans directLink)
        subst parent
        exact Nat.le_refl _
    | @inner between vertex prior last =>
        have same : parent = between := Option.some.inj (link.symm.trans last)
        subst parent
        exact Nat.le_of_lt (transitive_members_strict J headers (fun p v edge => strict v p edge) prior)
  cases oldLink : left vertex with
  | none =>
      cases newLink : right vertex with
      | none => rfl
      | some parent =>
          have oldMember := (families parent).mpr (TransitiveMembers.direct newLink)
          obtain ⟨other, headed⟩ := transitive_members_has_parent left oldMember
          rw [oldLink] at headed
          contradiction
  | some parent =>
      have newMember := (families parent).mp (TransitiveMembers.direct oldLink)
      obtain ⟨other, newLink⟩ := transitive_members_has_parent right newMember
      have oldMember := (families other).mpr (TransitiveMembers.direct newLink)
      have lower := parentBound left leftStrict parent other oldLink oldMember
      have upper := parentBound right rightStrict other parent newLink newMember
      have same : parent = other := Option.some.inj (J.pre_injective _ _ (Nat.le_antisymm upper lower))
      simp only [newLink, same]

/-- EVERY outside vertex, including h itself, keeps its canonical immediate
header. Current acceptance is derived from old HU, not a supplied oracle. -/
theorem common_header_oracle_outside_headers (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target) :
    ∃ oracle, collapse (withBackEdge I source target false) = some oracle ∧
      ∀ vertex, ¬ TransitiveMembers state.headers head vertex → state.headers vertex = oracle.headers vertex := by
  let current := withBackEdge I source target false
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  have oldHU := (j_reducible_iff_augmented_hu I valid registered unique).mp ⟨state, success⟩
  have currentHU := hu_under_deletion (withEdge_remove_graph_subset I source target) oldHU
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current currentValid registered unique).mpr currentHU
  have proper := (collapse_stage_invariant current registered unique oracleRun).links
  have currentStrict : StrictHeaders I.jungle oracle.headers :=
    fun v p link => proper_ancestor_pre_lt (proper v p link).1 (proper v p link).2
  refine ⟨oracle, oracleRun, ?_⟩
  intro vertex notMember
  apply header_value_ext_of_members I.jungle state.headers oracle.headers strict currentStrict vertex
  intro outer
  have natural := common_header_outside_natural_iff I valid registered unique success strict source target head found outside notTree outer vertex notMember
  exact ⟨fun old => natural_members_captured current registered unique oracleRun
      (natural.mpr (collapse_members_return I valid registered unique success old)),
    fun updated => natural_members_captured I registered unique success
      (natural.mp (collapse_members_return current currentValid registered unique oracleRun updated))⟩

/-- Canonical headers AND types are unchanged outside the closed original
common-header group. The head is explicitly included since dissolution may
change its type while leaving its own immediate header unchanged. -/
theorem common_header_oracle_outside_state_fields (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target) :
    ∃ oracle, collapse (withBackEdge I source target false) = some oracle ∧
      ∀ vertex, vertex ≠ head → ¬ TransitiveMembers state.headers head vertex →
        state.headers vertex = oracle.headers vertex ∧ state.types vertex = oracle.types vertex := by
  obtain ⟨oracle, oracleRun, headers⟩ := common_header_oracle_outside_headers I valid registered unique success strict source target head found outside notTree
  have different : source ≠ target := by
    intro same
    subst target
    exact outside (ancestor_refl I.jungle source)
  refine ⟨oracle, oracleRun, ?_⟩
  intro vertex notHead notMember
  exact ⟨headers vertex notMember, fixedDeletion_nonhead_oracle_type I valid registered unique success strict source target head
    found different notTree oracleRun vertex notHead⟩

end LNF.Reducible
