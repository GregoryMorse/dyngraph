module

public import LNF.ParentDepth
public import LNF.Reducible.Affected

public section

/-! Structural OLD-depth charging of the EXISTING affected and clear
operational relations. These source walks read committed old headers;
their stopping guards use the new jungle. Final empty-header inspections
are retained. No timestamp distance or desired cost bound is an input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

private theorem frozen_header_depth_lt (old : Jungle V) (headers : V → Option V)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node) (node : V) :
    parentDepth old (headers node) < parentDepth old (some node) := by
  cases link : headers node with
  | none => rw [parentDepth_none]; exact parentDepth_positive old node
  | some parent => exact proper_ancestor_depth_lt old (links node parent link).1 (links node parent link).2

/-- Each actual skipped header spends one unit of old depth; the returned
header retains its own old depth in the same accounting invariant. -/
theorem clearRun_old_depth_progress (old : Jungle V) (headers : V → Option V)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    {new : Jungle V} {affected : List V} {node : V} {current result : Option V} {skipped : List V}
    (run : ClearRun new headers affected node current result skipped) :
    skipped.length + parentDepth old result ≤ parentDepth old current := by
  induction run with
  | empty => simp only [List.length_nil, parentDepth_none, Nat.add_zero, Nat.le_refl]
  | keep => simp only [List.length_nil, Nat.zero_add, Nat.le_refl]
  | @drop head result skipped skip tail ih =>
      have lower := frozen_header_depth_lt old headers links head
      simp only [List.length_cons]
      omega

/-- Includes the final while-guard inspection, even if it sees NONE. -/
theorem clearRun_old_inspections_bound (old : Jungle V) (headers : V → Option V)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    {new : Jungle V} {affected : List V} {node : V} {current result : Option V} {skipped : List V}
    (run : ClearRun new headers affected node current result skipped) :
    skipped.length + 1 ≤ parentDepth old current + 1 := by
  have budget := clearRun_old_depth_progress old headers links run
  omega

/-- Starting at the source's committed header pays the final stop from the
source's extra real parent-depth unit. Unheaded sources are covered too. -/
theorem clearRun_from_source_old_inspections_bound (old : Jungle V) (headers : V → Option V)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    {new : Jungle V} {affected : List V} {node : V} {result : Option V} {skipped : List V}
    (run : ClearRun new headers affected node (headers node) result skipped) :
    skipped.length + 1 ≤ parentDepth old (some node) := by
  have budget := clearRun_old_inspections_bound old headers links run
  have lower := frozen_header_depth_lt old headers links node
  omega

/-- The inclusive affected walk contains at most the old starting depth,
including its first valid new ancestor. NONE is not a vertex. -/
theorem affectedRun_old_depth_length (old : Jungle V) (headers : V → Option V)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    {new : Jungle V} {origin : V} {current : Option V} {visited : List V}
    (run : AffectedRun new headers origin current visited) :
    visited.length ≤ parentDepth old current := by
  induction run with
  | empty => simp only [List.length_nil, parentDepth_none, Nat.le_refl]
  | @stop head ancestor => exact parentDepth_positive old head
  | @step head rest invalid tail ih =>
      have lower := frozen_header_depth_lt old headers links head
      simp only [List.length_cons]
      omega

theorem affectedChain_old_depth_length (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    (origin : V) (current : Option V) :
    (affectedChain old new headers strict origin current).length ≤ parentDepth old current :=
  affectedRun_old_depth_length old headers links (affectedChain_run old new headers strict origin current)

/-- One extra origin/terminal inspection is covered by the source depth. -/
theorem affectedChain_from_source_old_budget (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node) (origin : V) :
    (affectedChain old new headers strict origin (headers origin)).length + 1 ≤ parentDepth old (some origin) := by
  have budget := affectedChain_old_depth_length old new headers strict links origin (headers origin)
  have lower := frozen_header_depth_lt old headers links origin
  omega

/-- Counts the source's optional own-header addition plus every inclusive
old-header addition, before finite set coalescing removes repetitions. -/
theorem affectedFor_length_le_old_depth (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    (types : V → LoopType) (origin : V) :
    (affectedFor old new headers strict types origin).length ≤ parentDepth old (some origin) := by
  have budget := affectedChain_from_source_old_budget old new headers strict links origin
  by_cases headed : types origin = .reducible
  · simpa only [affectedFor, if_pos headed, List.singleton_append, List.length_cons] using budget
  · simp only [affectedFor, if_neg headed, List.nil_append]
    omega

variable [DecidableEq V]

/-- The actual clearLift computes its own bounded operational witness. -/
theorem clearLift_has_old_depth_run (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    (affected : List V) (node : V) :
    ∃ skipped, ClearRun new headers affected node (headers node) (clearLift old new headers strict affected node) skipped ∧
      skipped.length + 1 ≤ parentDepth old (some node) := by
  obtain ⟨skipped, run⟩ := clearClimb_run old new headers strict affected node (headers node)
  exact ⟨skipped, run, clearRun_from_source_old_inspections_bound old headers links run⟩

end LNF.Reducible
