module

public import LNF.Reducible.InsertionNoSourceLoopSourceFrame
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.Parent

public section

/-!
The actual enclosing extension closes the UPDATED predecessor boundary
for every output header family. Its frozen target read is preserved, and
the literal guard/capture places source in that read family. No current HU,
oracle, desired family or successful inner collection is an input.
Unchanged-edge boundaries and full forest completeness remain separate.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The actual enclosing phase preserves its frozen TARGET header exactly.
A real capture writes that same read header if target is in the body; all
other read/guard branches return the literal unchanged overlay. -/
theorem insertionEnclosingStages_target_header_frame (I : CollapseInputs V)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (source target : V) {after : Overlay V}
    (completed : insertionEnclosingStages I headers overlay proper source target = some after) :
    effectiveHeaders headers after.heads target = effectiveHeaders headers overlay.heads target := by
  cases read : effectiveHeaders headers overlay.heads target with
  | none =>
    have unchanged := insertionEnclosingStages_none I headers overlay proper source target read
    have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
    subst after
    exact read
  | some head =>
    let key := findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) source head
    by_cases guarded : key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head
    · cases collected : collectValidate (dynamicCollection I headers overlay proper head (fun v => decide (v = key))) with
      | none =>
        have rejected := insertionEnclosingStages_rejected I headers overlay proper source target head read guarded collected
        rw [rejected] at completed
        contradiction
      | some body =>
        have executed := insertionEnclosingStages_collected I headers overlay proper source target head read guarded collected
        have same : writeBody overlay head body = after := Option.some.inj (executed.symm.trans completed)
        subst after
        rw [writeBody_effective_headers]
        by_cases included : target ∈ body
        · rw [if_pos included]
        · rw [if_neg included]
          exact read
    · have unchanged : insertionEnclosingStages I headers overlay proper source target = some overlay := by
        rw [insertionEnclosingStages, read]
        dsimp only
        exact if_neg guarded
      have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
      subst after
      exact read

/-- The actual target-read family contains source after ANY accepting
enclosing phase, unless source IS that header. Negative guards resolve
through the actual frozen source group; a positive guard seeds its literal
lifted key, and successful validation captures the entire source group. -/
theorem insertionEnclosingStages_source_in_target_family (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (source target head : V)
    (read : effectiveHeaders headers overlay.heads target = some head) {after : Overlay V}
    (completed : insertionEnclosingStages I headers overlay proper source target = some after) :
    source = head ∨ TransitiveMembers (effectiveHeaders headers after.heads) head source := by
  let key := findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) source head
  have group := repair_lift_group I headers overlay proper head source
  change key = source ∨ TransitiveMembers (effectiveHeaders headers overlay.heads) key source at group
  by_cases guarded : key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head
  · let C := dynamicCollection I headers overlay proper head (fun v => decide (v = key))
    cases collected : collectValidate C with
    | none =>
      have rejected := insertionEnclosingStages_rejected I headers overlay proper source target head read guarded collected
      rw [rejected] at completed
      contradiction
    | some body =>
      have executed := insertionEnclosingStages_collected I headers overlay proper source target head read guarded collected
      have same : writeBody overlay head body = after := Option.some.inj (executed.symm.trans completed)
      subst after
      have seeded : C.seeds key = true := by
        change decide (key = key) = true
        simp only [decide_true]
      have included : key ∈ body := (collected_body_exact C registered collected key).mpr (PredClosure.seed seeded)
      right
      exact body_write_captures_group _ _ head body (writeBody_effective_headers headers overlay head body) key included group
  · have unchanged : insertionEnclosingStages I headers overlay proper source target = some overlay := by
      rw [insertionEnclosingStages, read]
      dsimp only
      exact if_neg guarded
    have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
    subst after
    by_cases atHead : key = head
    · rw [atHead] at group
      exact group.elim (fun equal => Or.inl equal.symm) Or.inr
    · have headed : effectiveHeaders headers overlay.heads key = some head :=
        Classical.byContradiction (fun absent => guarded ⟨atHead, absent⟩)
      have keyMember : TransitiveMembers (effectiveHeaders headers overlay.heads) head key := TransitiveMembers.direct headed
      exact Or.inr (group.elim (fun equal => equal ▸ keyMember) (transitive_members_compose _ keyMember))

/-- EVERY family in the ACTUAL enclosing output is closed at the updated
source-to-target pair. The preserved direct target header and captured
source group supply all outer families through literal header paths.
No wanted boundary, current HU/oracle or inner collection is supplied. -/
theorem insertionEnclosingStages_updated_pair_entries (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (source target : V) {after : Overlay V}
    (completed : insertionEnclosingStages I headers overlay proper source target = some after) :
    ∀ outer, source ≠ outer → TransitiveMembers (effectiveHeaders headers after.heads) outer target →
      TransitiveMembers (effectiveHeaders headers after.heads) outer source := by
  intro outer different member
  have frame := insertionEnclosingStages_target_header_frame I headers overlay proper source target completed
  cases read : effectiveHeaders headers overlay.heads target with
  | none =>
    have absent : effectiveHeaders headers after.heads target = none := frame.trans read
    obtain ⟨parent, link⟩ := transitive_members_has_parent (effectiveHeaders headers after.heads) member
    rw [absent] at link
    contradiction
  | some head =>
    have link : effectiveHeaders headers after.heads target = some head := frame.trans read
    have sourceGroup := insertionEnclosingStages_source_in_target_family I registered headers overlay proper source target head read completed
    rcases transitive_members_parent_cases (effectiveHeaders headers after.heads) link member with same | above
    · subst outer
      exact sourceGroup.elim (fun equal => False.elim (different equal)) id
    · exact sourceGroup.elim (fun equal => equal.symm ▸ above) (transitive_members_compose _ above)

end LNF.Reducible
