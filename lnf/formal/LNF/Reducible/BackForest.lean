module

public import LNF.Reducible.NaturalBack
import LNF.Reducible.Parent

public section

/-! Full immediate-header reconstruction for actual back insertion. The
only changed links are the newly captured representatives in the actual
body delta; all other parents are derived from the exact loop families. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- A new immediate parent other than the insertion target was already the
old immediate parent. Inherited outer-family growth cannot replace it. -/
theorem back_collapse_parent_frame (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (source head : V) (back : staticBack I source head = true)
    (oldFinal newFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (newRun : collapse (withBackEdge I source head true) = some newFinal)
    (v p : V) (different : p ≠ head) (link : newFinal.headers v = some p) :
    oldFinal.headers v = some p := by
  let current := withBackEdge I source head true
  have oldStrict := collapse_header_strict I registered unique oldRun
  have newStrict := collapse_header_strict current registered unique newRun
  have closest := (header_parent_iff_closest I.jungle newFinal.headers newStrict v p).mp link
  have family := (collapse_members_back_other I valid registered unique source head back oldFinal newFinal
    oldRun newRun p v different).mp closest.1
  have oldMember : TransitiveMembers oldFinal.headers p v := by
    rcases family with old | ⟨outer, inner⟩
    · exact old
    · have above := transitive_members_strict I.jungle oldFinal.headers oldStrict outer
      have below := closest.2 head inner
      omega
  apply (header_parent_iff_closest I.jungle oldFinal.headers oldStrict v p).mpr
  refine ⟨oldMember, ?_⟩
  intro candidate member
  exact closest.2 candidate (collapse_members_insert_mono I valid registered unique source head back
    oldFinal newFinal oldRun newRun member)

/-- Exact full header map written by committing the actual back-insertion delta. -/
theorem back_collapse_headers_delta (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (source head : V) (back : staticBack I source head = true)
    (oldFinal newFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (newRun : collapse (withBackEdge I source head true) = some newFinal)
    (delta : List V) (collected : backInsertionBody I registered unique oldFinal oldRun source head = some delta) :
    newFinal.headers = fun v => if v ∈ delta then some head else oldFinal.headers v := by
  let current := withBackEdge I source head true
  obtain ⟨canonical, canonicalRun, difference, _, _⟩ :=
    back_collect_delta_exact I registered unique source head back oldFinal newFinal oldRun newRun
  have actual : collectValidate (backCollection I registered unique oldFinal oldRun source head) = some delta :=
    (backInsertionBody_eq_collection I registered unique source head back oldFinal oldRun).symm.trans collected
  have same : canonical = delta := Option.some.inj (canonicalRun.symm.trans actual)
  subst canonical
  have oldBodies := (collapse_member_invariant I registered unique oldRun).bodies
  have newBodies := (collapse_member_invariant current registered unique newRun).bodies
  funext v
  by_cases added : v ∈ delta
  · rw [if_pos added]
    exact (newBodies head v).mp ((difference v).mp added).1
  · rw [if_neg added]
    cases link : newFinal.headers v with
    | none =>
      cases oldLink : oldFinal.headers v with
      | none => rfl
      | some p =>
        have newMember := collapse_members_insert_mono I valid registered unique source head back
          oldFinal newFinal oldRun newRun (TransitiveMembers.direct oldLink)
        obtain ⟨q, assigned⟩ := transitive_members_has_parent newFinal.headers newMember
        rw [link] at assigned
        contradiction
    | some p =>
      by_cases atHead : p = head
      · subst p
        have newMember := (newBodies head v).mpr link
        have oldMember : v ∈ oldFinal.bodies head := by
          by_cases previous : v ∈ oldFinal.bodies head
          · exact previous
          · exact False.elim (added ((difference v).mpr ⟨newMember, previous⟩))
        exact ((oldBodies head v).mp oldMember).symm
      · exact (back_collapse_parent_frame I valid registered unique source head back oldFinal newFinal
          oldRun newRun v p atHead link).symm

theorem collapse_body_empty_iff_no_members (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {finalState : CollapseState V} (success : collapse I = some finalState) (head : V) :
    finalState.bodies head = [] ↔ ∀ v, ¬ TransitiveMembers finalState.headers head v := by
  have bodies := (collapse_member_invariant I registered unique success).bodies
  constructor
  · intro empty v member
    obtain ⟨key, link⟩ := transitive_members_has_direct_child finalState.headers member
    have included := (bodies head key).mpr link
    rw [empty] at included
    exact List.not_mem_nil included
  · intro absent
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro key included
    exact absent key (TransitiveMembers.direct ((bodies head key).mp included))

/-- An insertion cannot remove a header, and an inherited family at another
header exists only if that old header already had members. -/
theorem back_collapse_type_frame (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (source head : V) (back : staticBack I source head = true)
    (oldFinal newFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (newRun : collapse (withBackEdge I source head true) = some newFinal)
    (candidate : V) (different : candidate ≠ head) : newFinal.types candidate = oldFinal.types candidate := by
  let current := withBackEdge I source head true
  have sameEmpty : (newFinal.bodies candidate).isEmpty = (oldFinal.bodies candidate).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    rw [List.isEmpty_iff, List.isEmpty_iff,
      collapse_body_empty_iff_no_members current registered unique newRun candidate,
      collapse_body_empty_iff_no_members I registered unique oldRun candidate]
    constructor
    · intro absent v member
      exact absent v (collapse_members_insert_mono I valid registered unique source head back
        oldFinal newFinal oldRun newRun member)
    · intro absent v member
      rcases (collapse_members_back_other I valid registered unique source head back oldFinal newFinal
        oldRun newRun candidate v different).mp member with old | ⟨outer, _⟩
      · exact absent v old
      · exact absent head outer
  rw [collapse_types_exact current registered unique newRun candidate,
    collapse_types_exact I registered unique oldRun candidate, sameEmpty,
    ← withBackEdge_diagonal I source head true ((staticBack_iff I source head).mp back).1 candidate]

/-- The inserted non-self back edge ensures the updated target is REDUCIBLE. -/
theorem back_collapse_target_type (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (source head : V) (back : staticBack I source head = true)
    (newFinal : CollapseState V) (newRun : collapse (withBackEdge I source head true) = some newFinal) :
    newFinal.types head = .reducible := by
  let current := withBackEdge I source head true
  have classification := (staticBack_iff I source head).mp back
  have natural : NaturalMembers current head source :=
    ⟨classification.1, classification.2, reach_edge
      ⟨classification.2, ancestor_refl I.jungle head, by simp [current, withBackEdge]⟩⟩
  have member := natural_members_captured current registered unique newRun natural
  have nonempty : newFinal.bodies head ≠ [] := by
    intro empty
    exact (collapse_body_empty_iff_no_members current registered unique newRun head).mp empty source member
  exact (collapse_type_invariant current registered unique newRun).reducibleExact head |>.mpr nonempty

end LNF.Reducible

