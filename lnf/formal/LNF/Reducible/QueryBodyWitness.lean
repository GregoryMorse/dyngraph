module

import LNF.Reducible.QueryBodyWork
public import LNF.Reducible.QueryTraceEvaluation
public import LNF.Reducible.SeedScanCostWitness

public section

/-! A concrete checked occurrence-index witness. The SAME accepted,
reachable TREE-deletion example from the original seed-scan review queries
c twice. Its first query records {b,z}, its second an empty body. Thus a
single static per-header body function cannot represent the actual rows.
No original witness/source/correction artifact is edited. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal CostWitness

private def queryWitnessState : MaintainedState Vertex := maintainedOfCollapse vertices oldOutput
private theorem queryWitnessForest : ForestExact oldInputs queryWitnessState :=
  ⟨oldOutput, oldRun, rfl, rfl⟩
private theorem queryWitnessRegion : SubtreeRegion oldJungle currentJungle (fun node => node ∈ moved) := by
  apply Or.inr
  refine ⟨.b, ?_⟩
  intro node
  rw [ancestor_iff_interval]
  cases node <;> decide

@[no_expose] def repeatedQueryBodyRows : List (Option Vertex × List Vertex) :=
  (rehangQueryTrace oldInputs currentInputs registered unique registered queryWitnessState queryWitnessForest
    moved queryWitnessRegion outsideParents).1

theorem repeatedQueryBodyRows_value : repeatedQueryBodyRows =
    [(some .b, []), (some .c, [.b, .z]), (some .z, []), (some .c, []), (some .a, []), (some .u, [])] := by
  let affected := affectedSet oldJungle currentJungle oldOutput.headers oldStrict oldOutput.types vertices moved
  let initial := clearingOverlay oldJungle currentJungle oldOutput.headers oldStrict vertices moved affected
  let proper := clearing_proper oldJungle currentJungle oldOutput.headers oldStrict
    (forest_exact_dominance_nested oldInputs registered unique queryWitnessState queryWitnessForest).ancestry
    vertices moved affected registered queryWitnessRegion outsideParents
  change (repairQueryTrace ⟨vertices, currentEdge, currentJungle⟩ registered oldOutput.headers candidates initial proper).1 = _
  rw [repairQueryTrace_eq_fuel, actualCandidates]
  unfold initial affected
  rw [clearingOverlay_eq_fuel, actualAffected]
  decide

/-- Two genuine occurrences of the SAME header have DIFFERENT bodies,
so actual query sums cannot use a single reused body function of h alone. -/
theorem repeatedQueryBodies_not_header_function :
    ¬ ∃ bodyOf : Vertex → List Vertex,
      ∀ head body, (some head, body) ∈ repeatedQueryBodyRows → body = bodyOf head := by
  rintro ⟨bodyOf, represented⟩
  have first : (some Vertex.c, [Vertex.b, Vertex.z]) ∈ repeatedQueryBodyRows := by
    rw [repeatedQueryBodyRows_value]
    decide
  have second : (some Vertex.c, []) ∈ repeatedQueryBodyRows := by
    rw [repeatedQueryBodyRows_value]
    decide
  have same := (represented .c [.b, .z] first).trans (represented .c [] second).symm
  contradiction

theorem repeatedQueryBodies_charges :
    degreeWork currentInputs (realRecordHeads repeatedQueryBodyRows) = 7 ∧
      closureRecordWork (inDegree currentInputs) repeatedQueryBodyRows = 2 := by
  rw [repeatedQueryBodyRows_value]
  decide

end LNF.Reducible
