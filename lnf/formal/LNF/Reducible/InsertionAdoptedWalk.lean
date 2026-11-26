module

public import LNF.Reducible.InsertionCompleteFamilyNoOp

public section

/-!
The actual shared reattachment walk of an adopted target subtree.
There is exactly one real outside parent: source. Registry uniqueness gives
the literal singleton starting-parent list, so the shared walk starts at source.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The computed starting-parent list of the whole adopted target subtree
is LITERALLY [source], including its order. This follows from exact subtree
membership, the actual TREE link, and the complete unique vertex registry. -/
theorem insertion_reattachment_parents_single (J : Jungle V) (vertices moved : List V)
    (registered : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (source target : V)
    (adopted : J.realTreeEdge source target) (subtree : ∀ v, v ∈ moved ↔ J.Anc target v) :
    reattachmentParents J vertices moved = [source] := by
  have sourceOutside : source ∉ moved := by
    intro included
    have reverse := ((ancestor_iff_interval J target source).mp ((subtree source).mp included)).1
    have forward := J.parent_strict target
    rw [adopted] at forward
    omega
  have targetMoved := (subtree target).mpr (ancestor_refl J target)
  have sourceMember : source ∈ reattachmentParents J vertices moved :=
    (reattachmentParents_mem J vertices moved registered source).mpr
      ⟨sourceOutside, target, targetMoved, adopted⟩
  have onlySource : ∀ p, p ∈ reattachmentParents J vertices moved → p = source := by
    intro p included
    obtain ⟨outside, v, member, parent⟩ := (reattachmentParents_mem J vertices moved registered p).mp included
    exact (insertion_subtree_boundary_parent J source target moved adopted subtree v p member parent outside).2
  cases starts : reattachmentParents J vertices moved with
  | nil =>
    rw [starts] at sourceMember
    contradiction
  | cons p rest =>
    have same := onlySource p (by rw [starts]; exact List.mem_cons_self ..)
    subst p
    have filteredUnique : (reattachmentParents J vertices moved).Nodup := unique.filter _
    rw [starts] at filteredUnique
    have noRepeat := (List.nodup_cons.mp filteredUnique).1
    have emptyRest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons p tail =>
        have same := onlySource p (by rw [starts]; exact List.mem_cons_of_mem source (List.mem_cons_self ..))
        exact False.elim (noRepeat (same ▸ List.mem_cons_self ..))
    rw [emptyRest]

/-- The ACTUAL shared walk starts at source and then follows its real
parents once. The entire computed list, order and seen set are derived;
a source-first walk is not a caller-supplied premise. -/
theorem insertion_reattachment_candidates_source_first (J : Jungle V) (vertices moved : List V)
    (registered : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (source target : V)
    (adopted : J.realTreeEdge source target) (subtree : ∀ v, v ∈ moved ↔ J.Anc target v) :
    reattachmentCandidates J vertices moved =
      source :: freshAncestors J (J.parent source) [source] := by
  rw [reattachmentCandidates, insertion_reattachment_parents_single J vertices moved registered unique source target adopted subtree,
    sharedAncestorWalks]
  simp only [sharedAncestorWalks, List.append_nil]
  exact freshAncestors_step J source [] List.not_mem_nil

/-- Every vertex AFTER source in its actual fresh parent walk is
strictly earlier than source. This includes source roots (empty tail) and
uses the real parent rank plus the processed ancestor witness. -/
theorem insertion_reattachment_tail_pre (J : Jungle V) (source head : V)
    (processed : head ∈ freshAncestors J (J.parent source) [source]) :
    J.pre (some head) < J.pre (some source) := by
  obtain ⟨parent, link, below, _⟩ := freshAncestors_sound J (J.parent source) [source] head processed
  have before := ((ancestor_iff_interval J head parent).mp below).1
  have smaller := J.parent_strict source
  rw [link] at smaller
  omega

end LNF.Reducible
