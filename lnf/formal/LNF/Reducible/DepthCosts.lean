module

public import LNF.ParentDepth
public import LNF.Reducible.Repair

public section

/-!
Structural depth and cardinality bounds for the ACTUAL query runs, root walks
and computed candidate phases. Old-header walks use OLD parent depth; repaired
overlay queries use CURRENT parent depth. No timestamp gap or wanted cost
bound is an input. The complete prototype time/adjacency refinement is separate.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u}

theorem climbRun_depth_bound {J : Jungle V} {headers : V → Option V} {head source result : V} {steps : Nat}
    (links : ∀ node parent, headers node = some parent → J.Anc parent node ∧ parent ≠ node)
    (run : ClimbRun J headers head source result steps) :
    steps + parentDepth J (some result) ≤ parentDepth J (some source) := by
  induction run with
  | stop _ => omega
  | @step node parent finish count link _ _ ih =>
    have lower := proper_ancestor_depth_lt J (links node parent link).1 (links node parent link).2
    omega

/-- Includes the final stop inspection, not just successful traversals. -/
theorem climbRun_inspections_le_depth {J : Jungle V} {headers : V → Option V}
    {head source result : V} {steps : Nat}
    (links : ∀ node parent, headers node = some parent → J.Anc parent node ∧ parent ≠ node)
    (run : ClimbRun J headers head source result steps) :
    steps + 1 ≤ parentDepth J (some source) := by
  have bound := climbRun_depth_bound links run
  have positive := parentDepth_positive J result
  omega

theorem findLoopHead_depth_bound (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers)
    (links : ∀ node parent, headers node = some parent → J.Anc parent node ∧ parent ≠ node)
    (vertices : List V) (registered : ∀ node, node ∈ vertices) (source head : V) :
    ∃ steps, ClimbRun J headers head source (findLoopHead J headers strict source head) steps ∧
      steps + 1 ≤ jungleDepth J vertices := by
  obtain ⟨steps, run, _⟩ := findLoopHead_run J headers strict source head
  exact ⟨steps, run, Nat.le_trans (climbRun_inspections_le_depth links run)
    (parentDepth_le_jungleDepth J vertices (registered source))⟩

/-- The actual frozen overlay's existing properness theorem supplies nesting. -/
theorem overlay_findLoopHead_depth_bound (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (source head : V) :
    ∃ steps, ClimbRun I.jungle (effectiveHeaders headers overlay.heads) head source
      (findLoopHeadOverlay I.jungle headers overlay.heads
        (properEffective_strict I.jungle headers overlay proper) source head) steps ∧
      steps + 1 ≤ jungleDepth I.jungle I.vertices :=
  findLoopHead_depth_bound I.jungle _ _ proper I.vertices registered source head

/-- Actual static stage links derive the bound; no header table is assumed. -/
theorem stage_findLoopHead_depth_bound (J : Jungle V) (processed : List V) (state : CollapseState V)
    (invariant : StageInvariant J processed state) (vertices : List V)
    (registered : ∀ node, node ∈ vertices) (source head : V) :
    ∃ steps, ClimbRun J state.headers head source
      (findLoopHead J state.headers (stage_strict_headers J processed state invariant) source head) steps ∧
      steps + 1 ≤ jungleDepth J vertices :=
  findLoopHead_depth_bound J state.headers _ invariant.links vertices registered source head

variable [DecidableEq V]

theorem freshAncestors_length_le_depth (J : Jungle V) (current : Option V) (seen : List V) :
    (freshAncestors J current seen).length ≤ parentDepth J current := by
  cases current with
  | none => rw [freshAncestors_none, parentDepth_none]; exact Nat.le_refl _
  | some node =>
    by_cases visited : node ∈ seen
    · rw [freshAncestors_seen J node seen visited]
      exact Nat.zero_le _
    · rw [freshAncestors_step J node seen visited, List.length_cons, parentDepth_some]
      exact Nat.add_le_add_right (freshAncestors_length_le_depth J (J.parent node) (node :: seen)) 1
termination_by J.pre current
decreasing_by exact J.parent_strict node

theorem sharedAncestorWalks_length_le_depth_sum (J : Jungle V) (starts seen : List V) :
    (sharedAncestorWalks J starts seen).length ≤ (starts.map (fun node => parentDepth J (some node))).sum := by
  induction starts generalizing seen with
  | nil => simp [sharedAncestorWalks]
  | cons first rest ih =>
    rw [sharedAncestorWalks, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (freshAncestors_length_le_depth J (some first) seen)
      (ih (freshAncestors J (some first) seen ++ seen))

theorem sharedAncestorWalks_length_le_vertices (J : Jungle V) (starts seen vertices : List V)
    (closed : SeenClosed J seen) (registered : ∀ node, node ∈ vertices) :
    (sharedAncestorWalks J starts seen).length ≤ vertices.length :=
  (sharedAncestorWalks_nodup J starts seen closed).length_le_of_subset (fun node _ => registered node)

theorem recomputeCandidates_length_le_vertices (J : Jungle V) (vertices moved affected : List V)
    (unique : vertices.Nodup) :
    (recomputeCandidates J vertices moved affected).length ≤ vertices.length := by
  apply (recomputeCandidates_nodup J vertices moved affected unique).length_le_of_subset
  intro node member
  rw [recomputeCandidates, reversePreorder_registered] at member
  exact (List.mem_filter.mp member).1

theorem reattachmentCandidates_length_le_vertices (J : Jungle V) (vertices moved : List V)
    (registered : ∀ node, node ∈ vertices) :
    (reattachmentCandidates J vertices moved).length ≤ vertices.length :=
  (reattachmentCandidates_nodup J vertices moved).length_le_of_subset (fun node _ => registered node)

/-- This holds for the actual concatenated sequence. Phase-local uniqueness
alone yields 2n, not the manuscript's stronger globally distinct K premise. -/
theorem repairCandidates_length_le_twice_vertices (old current : Jungle V)
    (headers : V → Option V) (strict : StrictHeaders old headers) (types : V → LoopType)
    (vertices moved : List V) (registered : ∀ node, node ∈ vertices) (unique : vertices.Nodup) :
    (repairCandidates old current headers strict types vertices moved).length ≤ 2 * vertices.length := by
  rw [repairCandidates, List.length_append]
  have first := recomputeCandidates_length_le_vertices current vertices moved
    (affectedSet old current headers strict types vertices moved) unique
  have second := reattachmentCandidates_length_le_vertices current vertices moved registered
  omega

/-- Real incoming edges only: virtual-root arcs contribute zero predecessors. -/
@[expose] def inDegree (I : CollapseInputs V) (target : V) : Nat :=
  (I.vertices.filter (fun source => I.edge source target)).length

@[expose] def degreeWork (I : CollapseInputs V) (nodes : List V) : Nat :=
  (nodes.map (inDegree I)).sum

@[expose] def edgeCount (I : CollapseInputs V) : Nat := degreeWork I I.vertices

omit [DecidableEq V] in
theorem inDegree_le_vertex_count (I : CollapseInputs V) (node : V) :
    inDegree I node ≤ I.vertices.length := List.length_filter_le _ _

omit [DecidableEq V] in
theorem degreeWork_nil (I : CollapseInputs V) : degreeWork I [] = 0 := rfl

omit [DecidableEq V] in
theorem degreeWork_cons (I : CollapseInputs V) (node : V) (rest : List V) :
    degreeWork I (node :: rest) = inDegree I node + degreeWork I rest := rfl

omit [DecidableEq V] in
theorem degreeWork_append (I : CollapseInputs V) (left right : List V) :
    degreeWork I (left ++ right) = degreeWork I left + degreeWork I right := by
  induction left with
  | nil => simp [degreeWork]
  | cons first rest ih => simp only [List.cons_append, degreeWork_cons, ih, Nat.add_assoc]

end LNF.Reducible
