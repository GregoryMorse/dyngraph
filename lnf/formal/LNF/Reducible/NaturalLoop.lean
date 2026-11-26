module

import LNF.Reducible.Boundary
public import LNF.Reducible.StaticCorrectness

public section

/-! Path semantics of the actual static loop forest. Transitive members
return to their header inside its DFS subtree; the converse is derived
from an actual post-header boundary and its single-entry invariant. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- Proper subtree vertices that can return to the header within that subtree. -/
@[expose] def NaturalMembers (I : CollapseInputs V) (head v : V) : Prop :=
  v ≠ head ∧ LocalBody (fun a b => I.edge a b = true) (I.jungle.Anc head) head v

/-- Every actually collected representative has a returning real-edge walk. -/
theorem static_body_returns (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (state : CollapseState V) (head : V)
    (subtree : ∀ v, I.jungle.Anc (state.owner v) v)
    {body : List V} (success : collectValidate (staticCollection I state head) = some body)
    {key : V} (included : key ∈ body) :
    Reach (inside (fun a b => I.edge a b = true) (I.jungle.Anc head)) key head := by
  have closure := (collected_body_exact _ registered success key).mp included
  induction closure with
  | @seed key selected =>
    obtain ⟨w, _, edge, _, below, owner⟩ := (staticSeeds_iff I state head key).mp selected
    have keyBelow := static_body_subtree I state head registered success
      ((collected_body_exact _ registered success key).mpr (PredClosure.seed selected))
    have tree := tree_path_inside (configurationOfInput I valid) keyBelow (owner ▸ subtree w)
    exact Reach.tail tree ⟨below, ancestor_refl I.jungle head, edge⟩
  | @pred key next expansion previous ih =>
    obtain ⟨_, w, _, edge, _, _, owner⟩ := (static_expansion_iff I state head key next).mp expansion
    have keyBelow := static_body_subtree I state head registered success
      ((collected_body_exact _ registered success key).mpr (PredClosure.pred expansion previous))
    have nextBelow := static_body_subtree I state head registered success
      ((collected_body_exact _ registered success next).mpr previous)
    have tree := tree_path_inside (configurationOfInput I valid) keyBelow (owner ▸ subtree w)
    have wBelow := ancestor_trans keyBelow (owner ▸ subtree w)
    exact reach_trans (Reach.tail tree ⟨wBelow, nextBelow, edge⟩)
      (ih ((collected_body_exact _ registered success next).mpr previous))

/-- The first real assignment event supplies the returning path; subsequent
static captures only retain the assigned link. -/
theorem collapse_header_returns (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {finalState : CollapseState V} (success : collapse I = some finalState)
    {head v : V} (link : finalState.headers v = some head) :
    Reach (inside (fun a b => I.edge a b = true) (I.jungle.Anc head)) v head := by
  obtain ⟨history, rest, before, body, split, prefixRun, _, _, collected, included, _⟩ :=
    collapse_parent_first_capture I registered unique success v head link
  have beforeInv := collapse_boundary_invariants I registered unique before head history rest split prefixRun
  exact static_body_returns I valid registered before head beforeInv.1.subtree collected included

/-- Nested returning paths stay in the enclosing subtree. -/
theorem collapse_members_return (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {finalState : CollapseState V} (success : collapse I = some finalState)
    {head v : V} (member : TransitiveMembers finalState.headers head v) : NaturalMembers I head v := by
  have below := collapse_member_subtree I registered unique success member
  have different : v ≠ head := by
    intro same
    have strict := transitive_members_strict I.jungle finalState.headers
      (collapse_header_strict I registered unique success) member
    rw [same] at strict
    exact Nat.lt_irrefl _ strict
  refine ⟨different, below, ?_⟩
  induction member with
  | direct link => exact collapse_header_returns I valid registered unique success link
  | @inner inner v old link ih =>
    have innerBelow := collapse_member_subtree I registered unique success old
    have innerPath := collapse_header_returns I valid registered unique success link
    have lifted : Reach (inside (fun a b => I.edge a b = true) (I.jungle.Anc head)) v inner :=
      reach_mono (fun a b edge =>
      ⟨ancestor_trans innerBelow edge.1, ancestor_trans innerBelow edge.2.1, edge.2.2⟩) innerPath
    have innerDifferent : inner ≠ head := by
      intro same
      have strict := transitive_members_strict I.jungle finalState.headers
        (collapse_header_strict I registered unique success) old
      rw [same] at strict
      exact Nat.lt_irrefl _ strict
    exact reach_trans lifted (ih innerBelow innerDifferent)

/-- The post-header group's single-entry and processed-back invariants
make it closed under every real predecessor in the header subtree. -/
theorem post_header_owner_predecessor_closed (I : CollapseInputs V) (head : V)
    (processed : List V) (state : CollapseState V)
    (entryInv : EntryInvariant I processed state) (processedHead : head ∈ processed)
    (root : state.owner head = head) (a b : V)
    (edge : inside (fun a b => I.edge a b = true) (I.jungle.Anc head) a b)
    (target : state.owner b = head) : state.owner a = head := by
  by_cases atHead : b = head
  · subst b
    by_cases same : a = head
    · subst a
      exact root
    · have classified := (staticBack_iff I a head).mpr ⟨same, edge.1⟩
      exact (entryInv.back head processedHead a edge.2.2 classified).trans root
  · by_cases captured : state.owner a = head
    · exact captured
    · have different : state.owner a ≠ state.owner b := fun same => captured (same.trans target)
      have entry := entryInv.entries a b edge.2.2 different
      exact False.elim (atHead (entry.trans target))

/-- Every returning subtree vertex is captured at the actual header stage,
and its resulting header path is retained by the whole later execution. -/
theorem natural_members_captured (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {finalState : CollapseState V} (success : collapse I = some finalState)
    {head v : V} (natural : NaturalMembers I head v) : TransitiveMembers finalState.headers head v := by
  obtain ⟨history, rest, before, after, split, prefixRun, headStep, tailRun⟩ :=
    collapse_after_boundary I registered finalState head success
  have beforeInv := collapse_boundary_invariants I registered unique before head history rest split prefixRun
  have beforeEntries := collapse_boundary_entry_invariant I registered unique before head history rest split prefixRun
  have ordered := reversePreorder_strict I unique
  rw [split, List.pairwise_append] at ordered
  have covered : ∀ key, key ∈ history.reverse ∨ key ∈ head :: rest := by
    intro key
    have included : key ∈ history ++ head :: rest := by
      rw [← split]
      exact (reversePreorder_registered I key).mpr (registered key)
    rcases List.mem_append.mp included with old | pending
    · exact Or.inl (List.mem_reverse.mpr old)
    · exact Or.inr pending
  have completeBefore := order_covers_before I head rest history.reverse covered
    (List.pairwise_cons.mp ordered.2.1).1
  have afterStructure := collapseStep_invariant I registered history.reverse before after head
    beforeInv.1 beforeInv.2.2 headStep
  have afterMembers := collapseStep_member_invariant I registered history.reverse before after head
    beforeInv.1 beforeInv.2.1 beforeInv.2.2 headStep
  have afterEntries := collapseStep_entry_invariant I registered history.reverse before after head
    beforeInv.1 beforeEntries beforeInv.2.2 completeBefore headStep
  have root := collapseStep_head_owner I before after head
    (stage_header_root I.jungle history.reverse before beforeInv.1 head beforeInv.2.2) headStep
  have propagate : ∀ {a b}, Reach (inside (fun a b => I.edge a b = true) (I.jungle.Anc head)) a b →
      after.owner b = head → after.owner a = head := by
    intro a b walk
    induction walk with
    | refl => exact fun owner => owner
    | @tail p q _ edge ih =>
      intro owner
      exact ih (post_header_owner_predecessor_closed I head (head :: history.reverse) after afterEntries
        List.mem_cons_self root p q edge owner)
  have owner : after.owner v = head := propagate natural.2.2 root
  have afterChain : Reach (HeaderEdge after.headers) head v := by
    rw [← owner]
    exact afterMembers.chains v
  have separated : ∀ other, other ∈ rest → ∀ p, p ∈ head :: history.reverse →
      I.jungle.pre (some other) < I.jungle.pre (some p) := by
    intro other included p previous
    rcases List.mem_cons.mp previous with current | old
    · subst p
      exact (List.pairwise_cons.mp ordered.2.1).1 other included
    · exact ordered.2.2 p (List.mem_reverse.mp old) other (List.mem_cons_of_mem head included)
  have finalChain : Reach (HeaderEdge finalState.headers) head v :=
    reach_mono (fun a b link => collapseStages_assigned_frame I registered rest (head :: history.reverse)
      after finalState (List.pairwise_cons.mp ordered.2.1).2 separated afterStructure afterMembers tailRun b a link) afterChain
  exact (header_members_iff_transitive I.jungle finalState.headers
    (collapse_header_strict I registered unique success) head v).mp ⟨Ne.symm natural.1, finalChain⟩

/-- Complete path characterization of the actual accepted static loop forest. -/
theorem collapse_members_iff_natural (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {finalState : CollapseState V} (success : collapse I = some finalState) (head v : V) :
    TransitiveMembers finalState.headers head v ↔ NaturalMembers I head v :=
  ⟨collapse_members_return I valid registered unique success,
   natural_members_captured I registered unique success⟩

end LNF.Reducible

