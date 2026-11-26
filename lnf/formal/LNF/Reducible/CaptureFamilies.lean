module

public import LNF.Reducible.RepairAcceptance
import LNF.Reducible.Parent

public section

/-! Exact transitive-family semantics of a real completed capture.
The head gains its old family and the old groups of captured keys. Earlier
captures retain every later-preorder loop family, including nested descendants. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem writeBody_effective_headers (headers : V → Option V) (overlay : Overlay V) (head : V) (body : List V) (v : V) :
    effectiveHeaders headers (writeBody overlay head body).heads v =
      if v ∈ body then some head else effectiveHeaders headers overlay.heads v := by
  by_cases included : v ∈ body
  · rw [effectiveHeaders, body_write_member overlay head body v included, if_pos included]
  · rw [effectiveHeaders, body_write_frame overlay head body v included, if_neg included]
    rfl

/-- Every old member of the captured head remains a member after its own write. -/
theorem body_write_keeps_members (old updated : V → Option V) (head : V) (body : List V)
    (writes : ∀ v, updated v = if v ∈ body then some head else old v)
    {v : V} (member : TransitiveMembers old head v) : TransitiveMembers updated head v := by
  induction member with
  | @direct v edge =>
    apply TransitiveMembers.direct
    rw [HeaderEdge, writes v]
    by_cases included : v ∈ body
    · rw [if_pos included]
    · rw [if_neg included]
      exact edge
  | @inner parent v _ edge ih =>
    by_cases included : v ∈ body
    · exact TransitiveMembers.direct (by rw [HeaderEdge, writes v, if_pos included])
    · exact TransitiveMembers.inner ih (by rw [HeaderEdge, writes v, if_neg included]; exact edge)

/-- A captured key brings its whole old header group, not just the stored representative. -/
theorem body_write_captures_group (old updated : V → Option V) (head : V) (body : List V)
    (writes : ∀ v, updated v = if v ∈ body then some head else old v)
    (key : V) (captured : key ∈ body) {v : V} (group : key = v ∨ TransitiveMembers old key v) :
    TransitiveMembers updated head v := by
  have root : TransitiveMembers updated head key := TransitiveMembers.direct (by rw [HeaderEdge, writes key, if_pos captured])
  rcases group with same | member
  · exact same ▸ root
  · induction member with
    | @direct v edge =>
      by_cases included : v ∈ body
      · exact TransitiveMembers.direct (by rw [HeaderEdge, writes v, if_pos included])
      · exact TransitiveMembers.inner root (by rw [HeaderEdge, writes v, if_neg included]; exact edge)
    | @inner parent v _ edge ih =>
      by_cases included : v ∈ body
      · exact TransitiveMembers.direct (by rw [HeaderEdge, writes v, if_pos included])
      · exact TransitiveMembers.inner ih (by rw [HeaderEdge, writes v, if_neg included]; exact edge)

/-- A proper completed write has this exact family delta, with no new-oracle premise. -/
theorem body_write_members_exact (J : Jungle V) (old updated : V → Option V) (head : V) (body : List V)
    (writes : ∀ v, updated v = if v ∈ body then some head else old v)
    (strict : ∀ p v, HeaderEdge updated p v → J.pre (some p) < J.pre (some v)) (v : V) :
    TransitiveMembers updated head v ↔ TransitiveMembers old head v ∨
      ∃ key, key ∈ body ∧ (key = v ∨ TransitiveMembers old key v) := by
  constructor
  · intro member
    induction member with
    | @direct v edge =>
      by_cases captured : v ∈ body
      · exact Or.inr ⟨v, captured, Or.inl rfl⟩
      · exact Or.inl (TransitiveMembers.direct (by rw [HeaderEdge, writes v, if_neg captured] at edge; exact edge))
    | @inner parent v previous edge ih =>
      by_cases captured : v ∈ body
      · have same : parent = head := Option.some.inj (edge.symm.trans (by rw [writes v, if_pos captured]))
        subst parent
        exact False.elim (Nat.lt_irrefl _ (transitive_members_strict J updated strict previous))
      · have oldEdge : HeaderEdge old parent v := by rw [HeaderEdge, writes v, if_neg captured] at edge; exact edge
        rcases ih with oldMember | ⟨key, included, same | group⟩
        · exact Or.inl (TransitiveMembers.inner oldMember oldEdge)
        · exact Or.inr ⟨key, included, Or.inr (TransitiveMembers.direct (same.symm ▸ oldEdge))⟩
        · exact Or.inr ⟨key, included, Or.inr (TransitiveMembers.inner group oldEdge)⟩
  · rintro (member | ⟨key, included, group⟩)
    · exact body_write_keeps_members old updated head body writes member
    · exact body_write_captures_group old updated head body writes key included group

/-- Actual collect/validate supplies the proper write premise and therefore the exact inherited-body semantics. -/
theorem dynamic_collect_members_exact (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    {body : List V} (collected : collectValidate (repairCollection I headers overlay proper head) = some body) (v : V) :
    TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) head v ↔
      TransitiveMembers (effectiveHeaders headers overlay.heads) head v ∨
      ∃ key, key ∈ body ∧ (key = v ∨ TransitiveMembers (effectiveHeaders headers overlay.heads) key v) := by
  have next := dynamic_collect_preserves_proper I registered headers overlay proper head collected
  exact body_write_members_exact I.jungle (effectiveHeaders headers overlay.heads)
    (effectiveHeaders headers (writeBody overlay head body).heads) head body (writeBody_effective_headers headers overlay head body)
    (fun p v edge => proper_ancestor_pre_lt (next v p edge).1 (next v p edge).2) v

omit [DecidableEq V] in
theorem transitive_members_ancestor_of_links (J : Jungle V) (headers : V → Option V)
    (links : ∀ v p, headers v = some p → J.Anc p v) {head v : V} (member : TransitiveMembers headers head v) : J.Anc head v := by
  induction member with
  | direct edge => exact links _ _ edge
  | inner _ edge ih => exact ancestor_trans ih (links _ _ edge)

omit [DecidableEq V] in
/-- Agreement for every parent target in a subtree preserves that subtree header's full member family. -/
theorem transitive_members_subtree_targets_frame (J : Jungle V) (old updated : V → Option V) (head : V)
    (oldLinks : ∀ v p, old v = some p → J.Anc p v) (newLinks : ∀ v p, updated v = some p → J.Anc p v)
    (same : ∀ v p, J.Anc head p → (old v = some p ↔ updated v = some p)) (v : V) :
    TransitiveMembers old head v ↔ TransitiveMembers updated head v := by
  constructor
  · intro member
    induction member with
    | @direct v edge => exact TransitiveMembers.direct ((same v head (ancestor_refl J head)).mp edge)
    | @inner parent v previous edge ih =>
      exact TransitiveMembers.inner ih ((same v parent (transitive_members_ancestor_of_links J old oldLinks previous)).mp edge)
  · intro member
    induction member with
    | @direct v edge => exact TransitiveMembers.direct ((same v head (ancestor_refl J head)).mpr edge)
    | @inner parent v previous edge ih =>
      exact TransitiveMembers.inner ih ((same v parent (transitive_members_ancestor_of_links J updated newLinks previous)).mpr edge)

/-- Frozen-query fixed points prevent an earlier capture from changing any parent target in a later header subtree. -/
theorem dynamic_collect_later_targets_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head other : V)
    {body : List V} (collected : collectValidate (repairCollection I headers overlay proper head) = some body)
    (later : I.jungle.pre (some head) < I.jungle.pre (some other)) (v parent : V) (below : I.jungle.Anc other parent) :
    effectiveHeaders headers overlay.heads v = some parent ↔
      effectiveHeaders headers (writeBody overlay head body).heads v = some parent := by
  by_cases captured : v ∈ body
  · have parentAfter : I.jungle.pre (some head) < I.jungle.pre (some parent) :=
      Nat.lt_of_lt_of_le later ((ancestor_iff_interval I.jungle other parent).mp below).1
    have oldNotParent : effectiveHeaders headers overlay.heads v ≠ some parent := by
      intro link
      have fixed := dynamic_collect_fixed I registered headers overlay proper head collected v captured
      have stopped := (overlay_findLoopHead_correct I.jungle headers overlay.heads
        (properEffective_strict I.jungle headers overlay proper) v head).1
      rw [fixed] at stopped
      apply climb_stop_disjoint stopped link
      intro contains
      have weak := contains.1
      omega
    have newNotParent : effectiveHeaders headers (writeBody overlay head body).heads v ≠ some parent := by
      rw [writeBody_effective_headers, if_pos captured]
      intro same
      have equal := Option.some.inj same
      rw [equal] at parentAfter
      exact Nat.lt_irrefl _ parentAfter
    exact ⟨fun link => False.elim (oldNotParent link), fun link => False.elim (newNotParent link)⟩
  · rw [writeBody_effective_headers, if_neg captured]

/-- Every proper descendant loop retains its entire family after an earlier completed capture. -/
theorem dynamic_collect_later_members_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head other : V)
    {body : List V} (collected : collectValidate (repairCollection I headers overlay proper head) = some body)
    (later : I.jungle.pre (some head) < I.jungle.pre (some other)) (v : V) :
    TransitiveMembers (effectiveHeaders headers overlay.heads) other v ↔
      TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) other v := by
  have next := dynamic_collect_preserves_proper I registered headers overlay proper head collected
  exact transitive_members_subtree_targets_frame I.jungle (effectiveHeaders headers overlay.heads)
    (effectiveHeaders headers (writeBody overlay head body).heads) other
    (fun v p edge => (proper v p edge).1) (fun v p edge => (next v p edge).1)
    (dynamic_collect_later_targets_frame I registered headers overlay proper head other collected later) v

end LNF.Reducible
