module
public import CycleFunctionalBridges

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem c_iterate_succ (step : CycleFunctional → CycleFunctional) (k : Nat) :
    cIterate step (k+1) = step (cIterate step k) := rfl

theorem c_add_pair (bound : Nat) (left right : ElectionRationalCycleTable) :
    cAdd bound [electionRationalCycleObservation left, electionRationalCycleObservation right] =
      electionRationalCycleObservation (electionRationalCycleAdd bound [left, right]) :=
  c_add_bridge bound [left, right]
theorem c_add_triple (bound : Nat) (a b c : ElectionRationalCycleTable) :
    cAdd bound [electionRationalCycleObservation a, electionRationalCycleObservation b,
      electionRationalCycleObservation c] =
      electionRationalCycleObservation (electionRationalCycleAdd bound [a, b, c]) :=
  c_add_bridge bound [a, b, c]

theorem c_tree_step_bridge (bound : Nat) (tree : ElectionRationalCycleTable) :
    cTreeStep bound (electionRationalCycleObservation tree) =
      electionRationalCycleObservation (electionRationalCycleTreeStep bound tree) := by
  simp only [cTreeStep, c_set_bridge, c_x_bridge, c_one_bridge, c_scale_bridge,
    c_add_pair, c_add_triple, c_mul_bridge]
  rfl
theorem c_tree_iteration_bridge (bound k : Nat) :
    cIterate (cTreeStep bound) k =
      electionRationalCycleObservation (electionRationalCycleTreeIteration bound k) := by
  induction k with
  | zero => exact c_zero_bridge
  | succ k ih => rw [c_iterate_succ, ih, c_tree_step_bridge]; rfl

theorem c_marked_iteration_bridge (bound k : Nat) :
    cIterate (fun m => cAdd bound [
      electionRationalCycleObservation (electionRationalCycleFinalCone bound),
      cScale bound 2 (cMul bound (cMul bound (cMul bound cX m)
        (electionRationalCycleObservation (electionRationalCycleFinalChild bound)))
        (electionRationalCycleObservation (electionRationalCycleFinalForest bound)))]) k =
      electionRationalCycleObservation (electionRationalCycleMarkedIteration bound k) := by
  induction k with
  | zero => exact c_zero_bridge
  | succ k ih =>
    rw [c_iterate_succ, ih]
    simp only [c_x_bridge, c_mul_bridge, c_scale_bridge, c_add_pair]
    rfl
theorem c_block_iteration_bridge (bound k : Nat) :
    cIterate (fun c => cMul bound cX (cCompose bound
      (electionRationalCycleObservation (electionRationalCycleFinalPhi bound)) c)) k =
      electionRationalCycleObservation (electionRationalCycleSeseIteration bound k) := by
  induction k with
  | zero => exact c_zero_bridge
  | succ k ih =>
    rw [c_iterate_succ, ih]
    simp only [c_x_bridge, c_compose_bridge, c_mul_bridge]
    rfl

/-- Proof-side tuple only. It is not imported by the independent statement. -/
def nativeCOperands (bound : Nat) : CycleFunctionalOperands :=
  ⟨electionRationalCycleObservation (electionRationalCycleTreeIteration bound (bound+1)),
   electionRationalCycleObservation (electionRationalCycleFinalForest bound),
   electionRationalCycleObservation (electionRationalCycleFinalCone bound),
   electionRationalCycleObservation (electionRationalCycleFinalChild bound),
   electionRationalCycleObservation (electionRationalCycleMarkedIteration bound (bound+1)),
   electionRationalCycleObservation (electionRationalCycleFinalMarkedProduct bound),
   electionRationalCycleObservation (electionRationalCycleFinalPhi bound),
   electionRationalCycleObservation (electionRationalCycleFinalSese bound),
   electionRationalCycleObservation (electionRationalCycleAllValidRootedResult bound)⟩

theorem c_operands_bridge (bound : Nat) : cOperands bound = nativeCOperands bound := by
  simp only [cOperands, c_tree_iteration_bridge, c_set_bridge]
  change _ = nativeCOperands bound
  have cone : cMul bound cX (cAdd bound [cScale bound 2
      (electionRationalCycleObservation (electionRationalCycleFinalForest bound)), cScale bound (-1) cOne]) =
      electionRationalCycleObservation (electionRationalCycleFinalCone bound) := by
    simp only [c_x_bridge, c_one_bridge, c_scale_bridge, c_add_pair, c_mul_bridge]
    rfl
  have child : cAdd bound [cScale bound 2
      (electionRationalCycleObservation (electionRationalCycleFinalForest bound)), cScale bound (-1) cOne,
      cScale bound (-1) (electionRationalCycleObservation (electionRationalCycleTreeIteration bound (bound+1)))] =
      electionRationalCycleObservation (electionRationalCycleFinalChild bound) := by
    simp only [c_one_bridge, c_scale_bridge, c_add_triple]
    rfl
  change (let tree := electionRationalCycleObservation (electionRationalCycleTreeIteration bound (bound+1))
    let forest := electionRationalCycleObservation (electionRationalCycleFinalForest bound)
    let g := cMul bound cX (cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne])
    let b := cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne, cScale bound (-1) tree]
    let m := cIterate (fun m => cAdd bound [g,
      cScale bound 2 (cMul bound (cMul bound (cMul bound cX m) b) forest)]) (bound+1)
    let p := cMul bound (cMul bound m b) forest
    let phi := cAdd bound [forest, p]
    let c := cIterate (fun c => cMul bound cX (cCompose bound phi c)) (bound+1)
    CycleFunctionalOperands.mk tree forest g b m p phi c (cCompose bound forest c)) = _
  simp only [cone, child, c_marked_iteration_bridge, c_mul_bridge]
  change (let phi := cAdd bound [electionRationalCycleObservation (electionRationalCycleFinalForest bound),
      electionRationalCycleObservation (electionRationalCycleFinalMarkedProduct bound)]
    let c := cIterate (fun c => cMul bound cX (cCompose bound phi c)) (bound+1)
    CycleFunctionalOperands.mk _ _ _ _ _ _ phi c
      (cCompose bound (electionRationalCycleObservation (electionRationalCycleFinalForest bound)) c)) = _
  rw [c_add_pair]
  change (let c := cIterate (fun c => cMul bound cX (cCompose bound
      (electionRationalCycleObservation (electionRationalCycleFinalPhi bound)) c)) (bound+1)
    CycleFunctionalOperands.mk _ _ _ _ _ _ _ c
      (cCompose bound (electionRationalCycleObservation (electionRationalCycleFinalForest bound)) c)) = _
  rw [c_block_iteration_bridge]
  dsimp only
  rw [c_compose_bridge]
  rfl

#print axioms c_operands_bridge
end ReducibleFlow.Statement
