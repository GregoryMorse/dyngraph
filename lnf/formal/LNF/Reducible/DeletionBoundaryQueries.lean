module

public import LNF.Reducible.DeletionSourceEnclosingCapture
import LNF.Reducible.DeletionSweepGroups

public section

/-! Frozen-query classification for real edges leaving the old common-h
family. Such an outside target is already its own representative, and its
original parent strictly encloses h. Non-back targets lie below h or in an
earlier completed DFS subtree; forward cross edges are excluded by DFS. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem deletion_boundary_query_fixed (I : CollapseInputs V) (headers : V → Option V)
    (strict : StrictHeaders I.jungle headers)
    (proper : ∀ v p, headers v = some p → I.jungle.Anc p v)
    (entries : FamilyEntries I headers) {head source target : V}
    (affected : TransitiveMembers headers head source) (outside : ¬ TransitiveMembers headers head target)
    (edge : I.edge source target = true) : findLoopHead I.jungle headers strict target head = target := by
  let query := findLoopHead I.jungle headers strict target head
  by_cases fixed : query = target
  · exact fixed
  · have owned : TransitiveMembers headers query target :=
      (findLoopHead_owns_source I.jungle headers strict target head).resolve_left fixed
    have sourceDifferent : source ≠ query := by
      intro same
      have below : TransitiveMembers headers head query := by simpa only [same] using affected
      exact outside (transitive_members_compose headers below owned)
    have sourceMember := entries query source target edge sourceDifferent owned
    rcases header_ancestors_comparable (transitive_members_reach affected) (transitive_members_reach sourceMember) with forward | backward
    · have first := header_reach_pre I.jungle headers (fun p v link => strict v p link) forward
      have last := transitive_members_strict I.jungle headers (fun p v link => strict v p link) owned
      have different : head ≠ target := by intro same; rw [same] at first; omega
      exact False.elim (outside ((header_members_iff_transitive I.jungle headers (fun p v link => strict v p link) head target).mp
        ⟨different, reach_trans forward (transitive_members_reach owned)⟩))
    · have enclosing : I.jungle.Anc query head := reach_simulate (fun p v link => proper v p link) backward
      have self := findLoopHead_enclosing_member I.jungle headers strict head query enclosing owned
      change TransitiveMembers headers query query at self
      have rank := transitive_members_strict I.jungle headers (fun p v link => strict v p link) self
      omega

omit [DecidableEq V] in
theorem deletion_boundary_parent_encloses (I : CollapseInputs V) (headers : V → Option V)
    (strict : StrictHeaders I.jungle headers) (entries : FamilyEntries I headers)
    {head source target level : V} (affected : TransitiveMembers headers head source)
    (outside : ¬ TransitiveMembers headers head target) (edge : I.edge source target = true)
    (headed : headers target = some level) : TransitiveMembers headers level head := by
  have targetMember : TransitiveMembers headers level target := TransitiveMembers.direct headed
  have sourceDifferent : source ≠ level := by
    intro same
    have below : TransitiveMembers headers head level := by simpa only [same] using affected
    exact outside (transitive_members_compose headers below targetMember)
  have sourceMember := entries level source target edge sourceDifferent targetMember
  have different : level ≠ head := by intro same; exact outside (by simpa only [same] using targetMember)
  rcases header_ancestors_comparable (transitive_members_reach affected) (transitive_members_reach sourceMember) with forward | backward
  · have first := header_reach_pre I.jungle headers (fun p v link => strict v p link) forward
    have last := strict target level headed
    have targetDifferent : head ≠ target := by intro same; rw [same] at first; omega
    exact False.elim (outside ((header_members_iff_transitive I.jungle headers (fun p v link => strict v p link) head target).mp
      ⟨targetDifferent, reach_trans forward (transitive_members_reach targetMember)⟩))
  · exact (header_members_iff_transitive I.jungle headers (fun p v link => strict v p link) level head).mp ⟨different, backward⟩

theorem deletion_nonback_target_placement (I : CollapseInputs V) (valid : ValidInput I)
    {head source target : V} (below : I.jungle.Anc head source) (edge : I.edge source target = true)
    (different : source ≠ target) (nonback : staticBack I source target = false) :
    (I.jungle.Anc head target ∧ head ≠ target) ∨ I.jungle.post (some target) < I.jungle.pre (some head) := by
  have notAbove : ¬ I.jungle.Anc target head := by
    intro above
    have back := (staticBack_iff I source target).mpr ⟨different, ancestor_trans above below⟩
    rw [nonback] at back
    cases back
  rcases I.jungle.interval_laminar (some head) (some target) with inside | contains | after | before
  · exact Or.inl ⟨(ancestor_iff_interval I.jungle head target).mpr inside,
      fun same => notAbove (by subst head; exact ancestor_refl I.jungle target)⟩
  · exact False.elim (notAbove ((ancestor_iff_interval I.jungle target head).mpr contains))
  · have order := I.jungle.interval_valid (some head)
    have rank : I.jungle.pre (some head) ≤ I.jungle.pre (some target) := by omega
    exact Or.inl ⟨white_path_step (configurationOfInput I valid) below edge rank,
      fun same => notAbove (by subst head; exact ancestor_refl I.jungle target)⟩
  · exact Or.inr before

end LNF.Reducible
