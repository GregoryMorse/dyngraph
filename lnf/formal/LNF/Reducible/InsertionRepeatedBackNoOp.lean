module

public import LNF.Reducible.InsertionRecomputeWithoutHU
import LNF.Reducible.DeletionSweepGroups

public section

/-!
Actual lifted repair seeds are absent once all current back sources at a
header are already transitive members. Complete natural families are not
required. Such queries leave the ENTIRE overlay and Option execution
unchanged, for arbitrary subsequent order and repetitions.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Own current back saturation excludes EVERY lifted seed using the
literal climb and not-already-headed guard. No natural-family completeness,
validity/HU oracle or successful collection premise is needed. -/
theorem repairSeeds_empty_of_back_members (I : CollapseInputs V)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    (backs : ∀ raw, I.edge raw head = true → staticBack I raw head = true →
      TransitiveMembers (effectiveHeaders headers overlay.heads) head raw) :
    I.vertices.any (repairSeeds I headers overlay proper head) ≠ true := by
  intro selected
  obtain ⟨key, _, seed⟩ := List.any_eq_true.mp selected
  obtain ⟨raw, _, edge, back, lifted, _, notHeaded⟩ :=
    (repairSeeds_iff I headers overlay proper head key).mp seed
  have headed := findLoopHead_member_parent I.jungle (effectiveHeaders headers overlay.heads)
    (properEffective_strict I.jungle headers overlay proper) head (backs raw edge back)
  change (effectiveHeaders headers overlay.heads)
    ((repairCollection I headers overlay proper head).lift raw) = some head at headed
  exact notHeaded (lifted ▸ headed)

/-- A back-saturated query is a literal no-op on the whole overlay,
record/type writes, rejection verdict and arbitrary following execution.
This is stronger than a family frame and needs only own back membership. -/
theorem repairStages_back_members_noop (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V)
    (backs : ∀ raw, I.edge raw head = true → staticBack I raw head = true →
      TransitiveMembers (effectiveHeaders headers overlay.heads) head raw) (rest : List V) :
    repairStages I registered headers (head :: rest) overlay proper =
      repairStages I registered headers rest overlay proper := by
  have empty := repairSeeds_empty_of_back_members I headers overlay proper head backs
  simp only [repairStages, if_neg empty]

/-- ANY sequence of already back-saturated queries returns the literal
same overlay, with no order or uniqueness restriction. This does not assume
their whole natural families are complete or a wanted successful payload. -/
theorem repairStages_all_back_members_noop (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (candidates : List V)
    (backs : ∀ head, head ∈ candidates → ∀ raw, I.edge raw head = true → staticBack I raw head = true →
      TransitiveMembers (effectiveHeaders headers overlay.heads) head raw) :
    repairStages I registered headers candidates overlay proper = some overlay := by
  induction candidates with
  | nil => rfl
  | cons head rest ih =>
    rw [repairStages_back_members_noop I registered headers overlay proper head (backs head (List.mem_cons_self ..)) rest]
    exact ih (fun query included => backs query (List.mem_cons_of_mem head included))

end LNF.Reducible
