module
public import DAGDepthFiniteBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem list_nat_maximum_le (entries : List Nat) (bound : Nat)
    (bounded : ∀ n, n ∈ entries → n ≤ bound) : listNatMaximum entries ≤ bound := by
  induction entries with
  | nil => exact Nat.zero_le _
  | cons first rest ih =>
    exact Nat.max_le.mpr ⟨bounded first List.mem_cons_self,
      ih (fun n member => bounded n (List.mem_cons.mpr (Or.inr member)))⟩

/-- Longest rank is attained by a path even when the acyclic relation
has several sources and is not fed by a distinguished root. -/
theorem finite_dag_depth_attained_path (vertices : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) (target : V) :
    ∃ source xs, Path E source xs target ∧ xs.length = DAGDepth vertices acyclic target := by
  apply (finite_acyclic_wellFounded vertices.elements vertices.complete acyclic).induction target
  intro v ih
  by_cases zero : DAGDepth vertices acyclic v = 0
  · exact ⟨v, [], .nil, zero.symm⟩
  · have positive : 0 < DAGDepth vertices acyclic v := by omega
    obtain ⟨a, edge, depth⟩ := dag_depth_positive_predecessor vertices acyclic positive
    obtain ⟨source, xs, path, size⟩ := ih a edge
    refine ⟨source, xs ++ [a], acyclic_walk_is_path acyclic
      (walk_append (path_to_walk path) (.cons edge .nil)), ?_⟩
    simp only [List.length_append, List.length_singleton, size]
    exact depth.symm

theorem finite_dag_depth_general_bound (vertices : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) (v : V) :
    DAGDepth vertices acyclic v + 1 ≤ vertices.elements.length := by
  obtain ⟨source, xs, path, size⟩ := finite_dag_depth_attained_path vertices acyclic v
  have bound := finite_path_length_bound vertices path
  rw [size] at bound
  exact bound

def finiteDAGRankStep (vertices : FiniteListing V) (E : V → V → Prop) [DecidableRel E]
    (rank : V → Nat) (v : V) : Nat :=
  listNatMaximum (vertices.elements.map (fun a => if E a v then rank a + 1 else 0))

/-- Bounded iteration is executable: neither well-founded choice nor
a topological-order oracle is used to compute the ranks. -/
def finiteDAGRankIter (vertices : FiniteListing V) (E : V → V → Prop) [DecidableRel E] : Nat → V → Nat
  | 0 => fun _ => 0
  | fuel + 1 => finiteDAGRankStep vertices E (finiteDAGRankIter vertices E fuel)

theorem finite_dag_rank_iter_saturated (vertices : FiniteListing V) {E : V → V → Prop}
    [DecidableRel E] (acyclic : Acyclic E) (fuel : Nat) (v : V)
    (enough : DAGDepth vertices acyclic v < fuel) :
    finiteDAGRankIter vertices E fuel v = DAGDepth vertices acyclic v := by
  induction fuel generalizing v with
  | zero => omega
  | succ fuel ih =>
    rw [dag_depth_equation vertices acyclic v]
    unfold finiteDAGRankIter finiteDAGRankStep dagDepthBody
    apply congrArg listNatMaximum
    apply List.map_congr_left
    intro a _
    by_cases edge : E a v
    · have increase := dag_depth_edge vertices acyclic edge
      have earlier : DAGDepth vertices acyclic a < fuel := by omega
      simp only [if_pos edge, dif_pos edge, ih a earlier]
    · simp [edge]

def finiteDAGComputedRank (vertices : FiniteListing V) (E : V → V → Prop) [DecidableRel E] : V → Nat :=
  finiteDAGRankIter vertices E vertices.elements.length

theorem finite_dag_computed_rank_exact (vertices : FiniteListing V) {E : V → V → Prop}
    [DecidableRel E] (acyclic : Acyclic E) (v : V) :
    finiteDAGComputedRank vertices E v = DAGDepth vertices acyclic v := by
  apply finite_dag_rank_iter_saturated
  have bound := finite_dag_depth_general_bound vertices acyclic v
  omega

theorem finite_dag_computed_rank_edge (vertices : FiniteListing V) {E : V → V → Prop}
    [DecidableRel E] (acyclic : Acyclic E) {a b : V} (edge : E a b) :
    finiteDAGComputedRank vertices E a + 1 ≤ finiteDAGComputedRank vertices E b := by
  rw [finite_dag_computed_rank_exact vertices acyclic a, finite_dag_computed_rank_exact vertices acyclic b]
  exact dag_depth_edge vertices acyclic edge

theorem finite_dag_computed_rank_bound (vertices : FiniteListing V) {E : V → V → Prop}
    [DecidableRel E] (acyclic : Acyclic E) (v : V) :
    finiteDAGComputedRank vertices E v + 1 ≤ vertices.elements.length := by
  rw [finite_dag_computed_rank_exact vertices acyclic v]
  exact finite_dag_depth_general_bound vertices acyclic v

end ReducibleFlow.Formal

