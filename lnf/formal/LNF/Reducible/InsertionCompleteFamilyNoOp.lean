module

public import LNF.Reducible.InsertionNoSourceLoopPrefix
import LNF.Reducible.DeletionSweepGroups

public section

/-!
A complete natural family excludes EVERY actual lifted repair seed.
This is a fact about the unmodified guard and header climb, not a replacement
collector. The literal stage leaves the entire overlay and tail run unchanged.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Actual lifted back seeds are empty when every natural member at this
header is already inherited. The real climb ends at a child headed by this
header, contradicting the seed's actual not-already-headed guard. -/
theorem repairSeeds_empty_of_natural_lower (I : CollapseInputs V)
    (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V)
    (lower : ∀ v, NaturalMembers I head v →
      TransitiveMembers (effectiveHeaders headers overlay.heads) head v) :
    I.vertices.any (repairSeeds I headers overlay proper head) ≠ true := by
  intro selected
  obtain ⟨key, _, seed⟩ := List.any_eq_true.mp selected
  obtain ⟨raw, _, edge, back, lifted, _, notHeaded⟩ :=
    (repairSeeds_iff I headers overlay proper head key).mp seed
  have guard := (staticBack_iff I raw head).mp back
  have natural : NaturalMembers I head raw :=
    ⟨guard.1, guard.2, reach_edge ⟨guard.2, ancestor_refl I.jungle head, edge⟩⟩
  have headed := findLoopHead_member_parent I.jungle (effectiveHeaders headers overlay.heads)
    (properEffective_strict I.jungle headers overlay proper) head (lower raw natural)
  change (effectiveHeaders headers overlay.heads)
    ((repairCollection I headers overlay proper head).lift raw) = some head at headed
  exact notHeaded (lifted ▸ headed)

/-- A complete natural family makes the LITERAL repair stage a no-op,
including its entire overlay, record/type writes, Option verdict and all
following stages. No successful local collection or wanted body is input. -/
theorem repairStages_complete_family_noop (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V)
    (lower : ∀ v, NaturalMembers I head v →
      TransitiveMembers (effectiveHeaders headers overlay.heads) head v) (rest : List V) :
    repairStages I registered headers (head :: rest) overlay proper =
      repairStages I registered headers rest overlay proper := by
  have empty := repairSeeds_empty_of_natural_lower I headers overlay proper head lower
  simp only [repairStages, if_neg empty]

end LNF.Reducible
