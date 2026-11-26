module

public import LNF.Reducible.Clearing
public import LNF.Reducible.Commit
public import LNF.Reducible.State

public section

/-! The complete clearing pass, recording only changed committed headers.
All lift reads remain frozen on the old map. The final effective ancestry
invariant follows from the proved lift result and D2 rigidity, including the
A-empty case where the source omits the global scan. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

@[expose] def emptyOverlay : Overlay V := ⟨fun _ => none, []⟩

@[expose] def writeLift (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected : List V) (overlay : Overlay V) (v : V) : Overlay V :=
  let target := clearLift old new headers strict affected v
  if target = headers v then overlay else
    ⟨fun w => if w = v then some target else overlay.heads w, overlay.records ++ [(none, [v])]⟩

@[expose] def clearPass (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected : List V) : List V → Overlay V → Overlay V
  | [], overlay => overlay
  | v :: rest, overlay => clearPass old new headers strict affected rest (writeLift old new headers strict affected overlay v)

@[expose] def liftRecords (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected selected : List V) : List (Option V × List V) :=
  (selected.filter (fun v => decide (clearLift old new headers strict affected v ≠ headers v))).map (fun v => (none, [v]))

theorem writeLift_heads (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected : List V) (overlay : Overlay V) (v w : V) :
    (writeLift old new headers strict affected overlay v).heads w =
      if w = v ∧ clearLift old new headers strict affected v ≠ headers v then
        some (clearLift old new headers strict affected v) else overlay.heads w := by
  by_cases same : clearLift old new headers strict affected v = headers v
  · simp [writeLift, same]
  · by_cases atVertex : w = v <;> simp [writeLift, same, atVertex]

theorem clearPass_heads (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected selected : List V) (overlay : Overlay V) (v : V) :
    (clearPass old new headers strict affected selected overlay).heads v =
      if v ∈ selected ∧ clearLift old new headers strict affected v ≠ headers v then
        some (clearLift old new headers strict affected v) else overlay.heads v := by
  induction selected generalizing overlay with
  | nil => simp [clearPass]
  | cons h rest ih =>
    rw [clearPass, ih, writeLift_heads]
    by_cases same : v = h
    · subst v
      by_cases changed : clearLift old new headers strict affected h ≠ headers h <;> simp [changed]
    · simp [List.mem_cons, same]

theorem clearPass_records (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected selected : List V) (overlay : Overlay V) :
    (clearPass old new headers strict affected selected overlay).records =
      overlay.records ++ liftRecords old new headers strict affected selected := by
  induction selected generalizing overlay with
  | nil => simp [clearPass, liftRecords]
  | cons v rest ih =>
    rw [clearPass, ih]
    by_cases same : clearLift old new headers strict affected v = headers v
    · simp [writeLift, same, liftRecords]
    · simp [writeLift, same, liftRecords, List.append_assoc]

theorem clearPass_effective (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected selected : List V) (v : V) :
    effectiveHeaders headers (clearPass old new headers strict affected selected emptyOverlay).heads v =
      if v ∈ selected then clearLift old new headers strict affected v else headers v := by
  unfold effectiveHeaders
  rw [clearPass_heads]
  by_cases included : v ∈ selected
  · by_cases same : clearLift old new headers strict affected v = headers v <;> simp [included, same, emptyOverlay]
  · simp [included, emptyOverlay]

theorem clearPass_prepared (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected selected : List V) :
    PreparedOverlay (clearPass old new headers strict affected selected emptyOverlay) := by
  intro record recorded _ v included
  have log := clearPass_records old new headers strict affected selected emptyOverlay
  change (clearPass old new headers strict affected selected emptyOverlay).records =
    liftRecords old new headers strict affected selected at log
  rw [log] at recorded
  obtain ⟨w, selectedChanged, sameRecord⟩ := List.mem_map.mp recorded
  subst record
  simp only [List.mem_singleton] at included
  subst v
  have selectedFacts := List.mem_filter.mp selectedChanged
  have changed : clearLift old new headers strict affected w ≠ headers w := by simpa using selectedFacts.2
  have value := clearPass_heads old new headers strict affected selected emptyOverlay w
  rw [if_pos ⟨selectedFacts.1, changed⟩] at value
  exact ⟨clearLift old new headers strict affected w, value⟩

/-- Source order: moved vertices first; a global scan occurs only when A is nonempty. -/
@[expose] def clearingVertices (vertices moved affected : List V) : List V :=
  moved ++ if affected = [] then [] else vertices.filter (fun v => decide (v ∉ moved))

theorem clearingVertices_moved (vertices moved affected : List V) (v : V) (included : v ∈ moved) :
    v ∈ clearingVertices vertices moved affected := List.mem_append_left _ included

theorem clearingVertices_unselected (vertices moved affected : List V) (registered : ∀ v, v ∈ vertices)
    (v : V) (outside : v ∉ clearingVertices vertices moved affected) : v ∉ moved ∧ affected = [] := by
  have notMoved : v ∉ moved := fun included => outside (clearingVertices_moved vertices moved affected v included)
  refine ⟨notMoved, ?_⟩
  by_cases empty : affected = []
  · exact empty
  · have scanned : v ∈ vertices.filter (fun w => decide (w ∉ moved)) := by simp [registered v, notMoved]
    have included : v ∈ clearingVertices vertices moved affected := by
      simp only [clearingVertices, if_neg empty]
      exact List.mem_append_right _ scanned
    exact False.elim (outside included)

@[expose] def clearingOverlay (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (vertices moved affected : List V) : Overlay V :=
  clearPass old new headers strict affected (clearingVertices vertices moved affected) emptyOverlay

/-- Both untouched committed links and newly written lifts avoid A and are proper new ancestors. -/
theorem clearing_effective_good (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (oldAncestors : ∀ v p, headers v = some p → old.Anc p v)
    (vertices moved affected : List V) (registered : ∀ v, v ∈ vertices)
    (region : SubtreeRegion old new (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.parent v = new.parent v) (v p : V)
    (link : effectiveHeaders headers (clearingOverlay old new headers strict vertices moved affected).heads v = some p) :
    p ∉ affected ∧ new.Anc p v ∧ p ≠ v := by
  change effectiveHeaders headers
    (clearPass old new headers strict affected (clearingVertices vertices moved affected) emptyOverlay).heads v = some p at link
  rw [clearPass_effective] at link
  by_cases scanned : v ∈ clearingVertices vertices moved affected
  · rw [if_pos scanned] at link
    exact clearLift_good old new headers strict affected v p link
  · rw [if_neg scanned] at link
    obtain ⟨notMoved, empty⟩ := clearingVertices_unselected vertices moved affected registered v scanned
    have newAncestor := (outside_moved_ancestry_iff old new (fun w => w ∈ moved) region parents p v notMoved).mp
      (oldAncestors v p link)
    have different : p ≠ v := by
      intro same
      have smaller := strict v p link
      rw [same] at smaller
      exact Nat.lt_irrefl _ smaller
    exact ⟨by rw [empty]; exact List.not_mem_nil, newAncestor, different⟩

theorem clearing_strict_effective (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (oldAncestors : ∀ v p, headers v = some p → old.Anc p v)
    (vertices moved affected : List V) (registered : ∀ v, v ∈ vertices)
    (region : SubtreeRegion old new (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.parent v = new.parent v) :
    StrictHeaders new (effectiveHeaders headers (clearingOverlay old new headers strict vertices moved affected).heads) := by
  intro v p link
  have good := clearing_effective_good old new headers strict oldAncestors vertices moved affected registered region parents v p link
  exact proper_ancestor_pre_lt good.2.1 good.2.2

theorem clearing_prepared (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (vertices moved affected : List V) : PreparedOverlay (clearingOverlay old new headers strict vertices moved affected) :=
  clearPass_prepared old new headers strict affected (clearingVertices vertices moved affected)

/-- The source's old R1 supplies the required committed-rank premise. -/
theorem maintained_strict_headers (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state) :
    StrictHeaders I.jungle state.headers := by
  intro v p link
  exact (forest_exact_dominance_nested I registered unique state forest).intervals p v (TransitiveMembers.direct link) |>.1

/-- Clearing, starting from a proved old forest, derives the input needed by every new climb. -/
theorem clearing_from_maintained (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (new : Jungle V) (moved affected : List V)
    (region : SubtreeRegion I.jungle new (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → I.jungle.parent v = new.parent v) :
    let strict := maintained_strict_headers I registered unique state forest
    let overlay := clearingOverlay I.jungle new state.headers strict I.vertices moved affected
    StrictHeaders new (effectiveHeaders state.headers overlay.heads) ∧ PreparedOverlay overlay := by
  dsimp
  have oldAncestors := (forest_exact_dominance_nested I registered unique state forest).ancestry
  exact ⟨clearing_strict_effective I.jungle new state.headers _ oldAncestors I.vertices moved affected registered region parents,
    clearing_prepared I.jungle new state.headers _ I.vertices moved affected⟩

end LNF.Reducible