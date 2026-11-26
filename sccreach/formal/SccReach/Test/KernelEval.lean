module

public import SccReach.Basic.Closure

/-! Kernel-evaluation spike (R11, bridged in R15): Warshall closure of the Appendix A graph (n = 10) by `decide`,
transferred to `Reaches` by `warshall_iff`. -/

namespace SccReach.Test

public section

open Digraph

/-- Appendix A edges, vertices shifted to 0..9. -/
@[expose] def appA : List (Nat × Nat) :=
  [(1,2),(1,3),(1,5),(2,7),(3,4),(4,9),(4,3),(4,7),(5,10),(5,6),(6,7),(7,8),(7,5),(7,6)]

@[expose] def adj : Mat 10 := fun i j => appA.contains (i.val + 1, j.val + 1)

example : warshall adj 0 9 = true := by decide
example : warshall adj 6 6 = true := by decide
example : warshall adj 7 0 = false := by decide

/-- number of reachable pairs in the closure (reachability by paths of length >= 1) -/
example : ((List.finRange 10).map fun i => ((List.finRange 10).filter fun j => warshall adj i j).length).sum = 45 := by
  decide

/-- Transfer to the path relation. -/
theorem appA_reaches_1_10 : (ofMat adj).Reaches 0 9 := (warshall_iff adj 0 9).1 (by decide)

theorem appA_not_reaches_8_1 : ¬ (ofMat adj).Reaches 7 0 := fun h => by
  have := (warshall_iff adj 7 0).2 h
  revert this; decide

end

end SccReach.Test
