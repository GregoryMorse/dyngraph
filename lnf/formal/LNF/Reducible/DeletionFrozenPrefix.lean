module

public import LNF.Reducible.DeletionRankPaths
import LNF.Reducible.DeletionSweepGroups

public section

/-! Frozen original-h queries on actual return prefixes of a surviving
original enclosing-loop child. Both descendant and completed-subtree
placements are covered; no desired captured or final family is an input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem natural_return_before_header (I : CollapseInputs V) {level key : V}
    (natural : NaturalMembers I level key) :
    ∃ last, Reach (inside (fun x y => I.edge x y = true)
        (fun v => I.jungle.Anc level v ∧ v ≠ level)) key last ∧
      I.edge last level = true ∧ staticBack I last level = true := by
  obtain ⟨last, target, allowed, history, step, outside⟩ :=
    reach_first_outside (edge := inside (fun x y => I.edge x y = true) (I.jungle.Anc level))
      (region := fun v => v ≠ level) natural.1 (by simp) natural.2.2
  have same : target = level := by
    by_cases equal : target = level
    · exact equal
    · exact False.elim (outside equal)
  subst target
  refine ⟨last, ?_, step.2.2, (staticBack_iff I last level).mpr ⟨allowed, step.1⟩⟩
  exact reach_mono (fun x y link => by
    rcases link with ⟨sourceDifferent, targetDifferent, sourceInside, targetInside, edge⟩
    exact ⟨⟨sourceInside, sourceDifferent⟩, ⟨targetInside, targetDifferent⟩, edge⟩) history

/-- Every queried representative along the return prefix has original
parent level and cannot itself contain h. Thus frozen queries admit it at
the enclosing level and preserve its whole old group. -/
theorem frozen_query_direct_child_prefix (I : CollapseInputs V) (valid : ValidInput I)
    (headers : V → Option V) (strict : StrictHeaders I.jungle headers)
    (proper : ∀ v p, headers v = some p → I.jungle.Anc p v)
    (entries : FamilyEntries I headers) (backs : SaturatedBackMembers I headers)
    (head level key : V) (above : I.jungle.Anc level head) (headed : headers key = some level)
    (placement : (I.jungle.Anc head key ∧ head ≠ key) ∨ I.jungle.post (some key) < I.jungle.pre (some head))
    {vertex : V}
    (history : Reach (inside (fun x y => I.edge x y = true)
      (fun v => I.jungle.Anc level v ∧ v ≠ level)) key vertex)
    (member : TransitiveMembers headers level vertex) :
    let representative := findLoopHead I.jungle headers strict vertex head
    headers representative = some level ∧ ¬ I.jungle.Anc representative head := by
  dsimp only
  let representative := findLoopHead I.jungle headers strict vertex head
  have represented : TransitiveMembers headers level representative :=
    findLoopHead_enclosing_member I.jungle headers strict head level above member
  have someParent : ∃ parent, headers representative = some parent := by
    cases represented with
    | direct link => exact ⟨_, link⟩
    | inner prior link => exact ⟨_, link⟩
  obtain ⟨parent, link⟩ := someParent
  have contains : I.jungle.Anc parent head := by
    rcases (findLoopHead_correct I.jungle headers strict vertex head).1 with absent | ⟨current, read, containing⟩
    · have impossible : (none : Option V) = some parent := absent.symm.trans link
      cases impossible
    · have same : current = parent := Option.some.inj (read.symm.trans link)
      subst current
      exact (ancestor_iff_interval I.jungle parent head).mpr containing
  have parentIsLevel : parent = level := by
    by_cases same : parent = level
    · exact same
    · have nested : TransitiveMembers headers level parent := by
        rcases header_member_parent_of_link headers represented link with equal | nested
        · exact False.elim (same equal.symm)
        · exact nested
      have rawMember : TransitiveMembers headers parent vertex := by
        rcases findLoopHead_owns_source I.jungle headers strict vertex head with equal | inherited
        · simpa only [representative, equal] using (TransitiveMembers.direct link)
        · exact transitive_members_compose headers (TransitiveMembers.direct link) inherited
      rcases familyEntries_walk_entry I headers entries (fun v => I.jungle.Anc level v ∧ v ≠ level)
          parent history rawMember with initialMember | reached
      · rcases header_member_parent_of_link headers initialMember headed with equal | reverse
        · exact False.elim (same equal)
        · have forwardRank := transitive_members_strict I.jungle headers (fun p v read => strict v p read) nested
          have reverseRank := transitive_members_strict I.jungle headers (fun p v read => strict v p read) reverse
          omega
      · exact False.elim (direct_child_head_confinement I valid headers strict proper entries backs headed placement parent contains reached)
  have originalParent : headers representative = some level := by simpa only [parentIsLevel] using link
  refine ⟨originalParent, ?_⟩
  intro containing
  have entry : TransitiveMembers headers representative key ∨
      Reach (inside (fun x y => I.edge x y = true)
        (fun v => I.jungle.Anc level v ∧ v ≠ level)) key representative := by
    rcases findLoopHead_owns_source I.jungle headers strict vertex head with equal | inherited
    · right
      simpa only [representative, equal] using history
    · exact familyEntries_walk_entry I headers entries (fun v => I.jungle.Anc level v ∧ v ≠ level)
        representative history inherited
  rcases entry with initialMember | reached
  · rcases header_member_parent_of_link headers initialMember headed with equal | reverse
    · have rank := transitive_members_strict I.jungle headers (fun p v read => strict v p read) represented
      rw [equal] at rank
      omega
    · have forwardRank := transitive_members_strict I.jungle headers (fun p v read => strict v p read) represented
      have reverseRank := transitive_members_strict I.jungle headers (fun p v read => strict v p read) reverse
      omega
  · exact direct_child_head_confinement I valid headers strict proper entries backs headed placement representative containing reached

end LNF.Reducible
