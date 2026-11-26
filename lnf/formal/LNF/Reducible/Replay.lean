module

import LNF.Reducible.QueryFacts
public import LNF.Reducible.RepairStages

public section

/-! Duplicate-candidate elimination for actual repair execution. A completed
closure absorbs every remaining live back seed at its header, so an immediate
repeat has no writes. Intervening candidates and general order commutation
need their additional forest/localization proof. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

theorem repairStages_seedless (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (head : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (empty : I.vertices.any (repairSeeds I headers overlay proper head) = false) :
    repairStages I registered headers (head :: rest) overlay proper =
      repairStages I registered headers rest overlay proper := by
  rw [repairStages]
  simp only [empty, Bool.false_eq_true, if_false]

/-- The same header cannot write a second record immediately after completion. -/
theorem repairStages_repeat_completed (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (head : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) {body : List V}
    (collected : collectValidate (dynamicCollection I headers overlay proper head
      (repairSeeds I headers overlay proper head)) = some body) :
    repairStages I registered headers (head :: rest) (writeBody overlay head body)
      (dynamic_collect_preserves_proper I registered headers overlay proper head collected) =
    repairStages I registered headers rest (writeBody overlay head body)
      (dynamic_collect_preserves_proper I registered headers overlay proper head collected) :=
  repairStages_seedless I registered headers head rest _ _
    (dynamic_collect_seeds_empty I registered headers overlay proper head collected)

/-- Exact program equality covers seeded success, seeded abort and seedless cases. -/
theorem repairStages_consecutive_duplicate (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (head : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    repairStages I registered headers (head :: head :: rest) overlay proper =
      repairStages I registered headers (head :: rest) overlay proper := by
  by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
  · cases collected : collectValidate (dynamicCollection I headers overlay proper head
      (repairSeeds I headers overlay proper head)) with
    | none =>
      rw [repairStages_rejected I registered headers head (head :: rest) overlay proper seeded collected,
        repairStages_rejected I registered headers head rest overlay proper seeded collected]
    | some body =>
      rw [repairStages_collected I registered headers head (head :: rest) overlay proper seeded body collected,
        repairStages_collected I registered headers head rest overlay proper seeded body collected]
      exact repairStages_repeat_completed I registered headers head rest overlay proper collected
  · exact repairStages_seedless I registered headers head (head :: rest) overlay proper (Bool.eq_false_iff.mpr seeded)

end LNF.Reducible