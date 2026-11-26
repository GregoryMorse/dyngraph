module

public import LNF.Reducible.RepairAttemptTrace
import LNF.Reducible.SeedWorkBounds

public section

/-! Cost multiplicities for the actual repair execution, whether accepted
or rejected. The last failed collector's popped prefix is included. These
are structural real-adjacency and pop charges; physical implementation
and the remaining whole runtime terms require separate refinement. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem repairAttemptTrace_queries_degree_le_twice_edges (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (first second : List V) (uniqueFirst : first.Nodup) (uniqueSecond : second.Nodup)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    degreeWork I (repairAttemptTrace I registered headers (first ++ second) overlay proper).1 ≤ 2 * edgeCount I := by
  have chronologyBound := degreeWork_le_of_sublist I
    (repairAttemptTrace_queries_sublist I registered headers (first ++ second) overlay proper)
  rw [degreeWork_append] at chronologyBound
  have left := degreeWork_le_edges_of_nodup I first uniqueFirst (fun node _ => registered node)
  have right := degreeWork_le_edges_of_nodup I second uniqueSecond (fun node _ => registered node)
  omega

/-- Every actual attempt occurrence, including the rejected prefix, counts. -/
theorem repairAttemptTrace_body_incidence_le_twice_depth (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (first second : List V) (uniqueFirst : first.Nodup) (uniqueSecond : second.Nodup)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (node : V) :
    bodyIncidence (repairAttemptTrace I registered headers (first ++ second) overlay proper).2.1 node ≤
      2 * parentDepth I.jungle (some node) := by
  have schedule := (repairAttemptTrace_heads_sublist_queries I registered headers (first ++ second) overlay proper).trans
    (repairAttemptTrace_queries_sublist I registered headers (first ++ second) overlay proper)
  have bodies := repairAttemptTrace_body_facts I registered headers (first ++ second) overlay proper
  exact bodyIncidence_le_twice_depth I.jungle _ first second uniqueFirst uniqueSecond schedule
    (fun head body recorded key member => (bodies head body recorded).2 key member |>.1) node

/-- No successful-run premise: predecessor charges of failed partial work
are included in the same two-phase budget. -/
theorem repairAttemptTrace_body_degree_le_twice_depth_edges (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (first second : List V) (uniqueFirst : first.Nodup) (uniqueSecond : second.Nodup)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    closureRecordWork (inDegree I) (repairAttemptTrace I registered headers (first ++ second) overlay proper).2.1 ≤
      2 * edgeCount I * jungleDepth I.jungle I.vertices := by
  have schedule := (repairAttemptTrace_heads_sublist_queries I registered headers (first ++ second) overlay proper).trans
    (repairAttemptTrace_queries_sublist I registered headers (first ++ second) overlay proper)
  have bodies := repairAttemptTrace_body_facts I registered headers (first ++ second) overlay proper
  exact closureRecordWork_le_twice_depth_weight I.jungle (inDegree I) _ I.vertices first second
    registered uniqueFirst uniqueSecond schedule
    (fun head body recorded => (bodies head body recorded).1)
    (fun head body recorded key member => (bodies head body recorded).2 key member |>.1)

theorem repairAttemptTrace_pop_work_le_degrees (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    closureRecordWork (fun _ => 1) (repairAttemptTrace I registered headers candidates overlay proper).2.1 ≤
      closureRecordWork (inDegree I) (repairAttemptTrace I registered headers candidates overlay proper).2.1 := by
  have facts := repairAttemptTrace_body_facts I registered headers candidates overlay proper
  apply vertexWeightSum_mono
  rintro ⟨head, body⟩ recorded
  cases head with
  | none => exact Nat.le_refl _
  | some head =>
    apply vertexWeightSum_mono
    intro node member
    have structural := (facts head body recorded).2 node member
    exact proper_descendant_inDegree_positive I valid registered head node structural.1 structural.2

theorem repairAttemptTrace_pop_work_le_twice_depth_edges (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (first second : List V) (uniqueFirst : first.Nodup) (uniqueSecond : second.Nodup)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    closureRecordWork (fun _ => 1) (repairAttemptTrace I registered headers (first ++ second) overlay proper).2.1 ≤
      2 * edgeCount I * jungleDepth I.jungle I.vertices :=
  Nat.le_trans (repairAttemptTrace_pop_work_le_degrees I valid registered headers (first ++ second) overlay proper)
    (repairAttemptTrace_body_degree_le_twice_depth_edges I registered headers first second uniqueFirst uniqueSecond overlay proper)

@[expose] def rehangAttemptTrace (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    List V × List (Option V × List V) × Option (Overlay V) :=
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let overlay := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  repairAttemptTrace current registered state.headers candidates overlay proper

theorem rehangAttemptTrace_result (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).2.2 =
      rehangStages old current oldRegistered oldUnique registered state forest moved region parents :=
  repairAttemptTrace_result current registered state.headers _ _ _

theorem rehangAttemptTrace_queries_sublist (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).1.Sublist
      (repairCandidates old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) :=
  repairAttemptTrace_queries_sublist current registered state.headers _ _ _

theorem rehangAttemptTrace_seed_degree_le_twice_edges (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    degreeWork current (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).1 ≤
      2 * edgeCount current :=
  Nat.le_trans (degreeWork_le_of_sublist current
    (rehangAttemptTrace_queries_sublist old current oldRegistered oldUnique registered state forest moved region parents))
    (rehangCandidates_degree_le_twice_edges old current oldRegistered oldUnique registered state forest moved)

/-- The complete source-order stage caller, with its actual clearing and
both actual phase lists. Acceptance and current HU are not assumptions. -/
theorem rehangAttemptTrace_body_degree_le_twice_depth_edges (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    closureRecordWork (inDegree current)
      (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).2.1 ≤
        2 * edgeCount current * jungleDepth current.jungle current.vertices := by
  unfold rehangAttemptTrace repairCandidates
  exact repairAttemptTrace_body_degree_le_twice_depth_edges current registered state.headers _ _
    (recomputeCandidates_nodup current.jungle old.vertices moved _ oldUnique)
    (reattachmentCandidates_nodup current.jungle old.vertices moved) _ _

theorem rehangAttemptTrace_pop_work_le_twice_depth_edges (old current : CollapseInputs V)
    (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    closureRecordWork (fun _ => 1)
      (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).2.1 ≤
        2 * edgeCount current * jungleDepth current.jungle current.vertices := by
  unfold rehangAttemptTrace repairCandidates
  exact repairAttemptTrace_pop_work_le_twice_depth_edges current valid registered state.headers _ _
    (recomputeCandidates_nodup current.jungle old.vertices moved _ oldUnique)
    (reattachmentCandidates_nodup current.jungle old.vertices moved) _ _

/-- Complete traced seed plus body predecessor-degree charges, including
any failed final attempt. This is not the complete physical runtime. -/
theorem rehangAttemptTrace_adjacency_work_le (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents
    degreeWork current trace.1 + closureRecordWork (inDegree current) trace.2.1 ≤
      2 * edgeCount current * (jungleDepth current.jungle current.vertices + 1) := by
  dsimp only
  have seed := rehangAttemptTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique registered state forest moved region parents
  have body := rehangAttemptTrace_body_degree_le_twice_depth_edges old current oldRegistered oldUnique registered state forest moved region parents
  rw [Nat.mul_add, Nat.mul_one]
  omega

end LNF.Reducible
