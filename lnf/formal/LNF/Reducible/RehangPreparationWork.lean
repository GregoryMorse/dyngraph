module

public import LNF.Reducible.ClearPassWork
public import LNF.Reducible.DepthCosts

public section

/-! The actual maintained rehang preparation: computed A, source-selected
clearing and its frozen old-header reads. Old R1 derives all nesting facts.
OLD walk costs and CURRENT overlay-query costs are stated separately;
interpreting the manuscript's single d and full physical costs remains
an explicit source/refinement obligation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def affectedWalkTrace (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (moved : List V) : List (V × List V) :=
  moved.map (fun origin => (origin, affectedChain old new headers strict origin (headers origin)))

/-- Inclusive real-header visits plus one origin/terminal overhead unit.
Full scalar/hash/container operation charging is not hidden in this metric. -/
@[expose] def affectedWalkInspectionWork (walks : List (V × List V)) : Nat :=
  vertexWeightSum (fun walk => walk.2.length + 1) walks

theorem affectedWalkTrace_keys (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (moved : List V) :
    (affectedWalkTrace old new headers strict moved).map Prod.fst = moved := by
  simp only [affectedWalkTrace, List.map_map]
  exact List.map_id moved

theorem affectedWalkTrace_runs (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (moved : List V) (origin : V) (visited : List V)
    (recorded : (origin, visited) ∈ affectedWalkTrace old new headers strict moved) :
    AffectedRun new headers origin (headers origin) visited := by
  obtain ⟨node, _, same⟩ := List.mem_map.mp recorded
  have first : node = origin := congrArg Prod.fst same
  have second : affectedChain old new headers strict node (headers node) = visited := congrArg Prod.snd same
  subst origin
  rw [← second]
  exact affectedChain_run old new headers strict node (headers node)

/-- The actual moved-origin walks retain repeated visits and derive their
OLD-depth charge, before affected-set coalescing. -/
theorem affectedWalkTrace_cost_le_moved_old_depth (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    (vertices moved : List V) (registered : ∀ node, node ∈ vertices) :
    affectedWalkInspectionWork (affectedWalkTrace old new headers strict moved) ≤ moved.length * jungleDepth old vertices := by
  induction moved with
  | nil => exact Nat.zero_le _
  | cons origin rest ih =>
      change (affectedChain old new headers strict origin (headers origin)).length + 1 +
          affectedWalkInspectionWork (affectedWalkTrace old new headers strict rest) ≤
        (rest.length + 1) * jungleDepth old vertices
      have originBound := Nat.le_trans (affectedChain_from_source_old_budget old new headers strict links origin)
        (parentDepth_le_jungleDepth old vertices (registered origin))
      rw [Nat.add_mul, Nat.one_mul]
      omega

variable [DecidableEq V]

private theorem maintained_old_nested_headers (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state) :
    ∀ node parent, state.headers node = some parent → I.jungle.Anc parent node ∧ parent ≠ node := by
  intro node parent link
  refine ⟨(forest_exact_dominance_nested I registered unique state forest).ancestry node parent link, ?_⟩
  intro same
  have smaller := maintained_strict_headers I registered unique state forest node parent link
  subst parent
  exact Nat.lt_irrefl _ smaller

/-- Actual old R1, actual computed affected set and actual selected clearing
produce the walk trace and n_A bound; neither new HU nor repair success is
an input. Moved Nodup is the structural source-set representation. -/
theorem maintained_rehang_clearing_work (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V) (uniqueMoved : moved.Nodup) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let nA := if affected = [] then moved.length else old.vertices.length
    ∃ walks, ClearPassWorkRun old.jungle current.jungle state.headers strict affected
        (clearingVertices old.vertices moved affected) emptyOverlay initial walks ∧
      clearWalkInspectionWork walks ≤ nA * jungleDepth old.jungle old.vertices ∧
      initial.records.length ≤ nA := by
  exact clearingOverlay_has_bounded_work_trace old.jungle current.jungle state.headers _
    (maintained_old_nested_headers old oldRegistered oldUnique state forest) old.vertices moved _ oldRegistered oldUnique uniqueMoved

/-- Complete phase-zero OLD-header walk charge: actual affected walks plus
actual clear pass, with the computed branch-sensitive n_A. -/
theorem maintained_rehang_preparation_old_work (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V) (uniqueMoved : moved.Nodup) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let nA := if affected = [] then moved.length else old.vertices.length
    ∃ walks, ClearPassWorkRun old.jungle current.jungle state.headers strict affected
        (clearingVertices old.vertices moved affected) emptyOverlay initial walks ∧
      affectedWalkInspectionWork (affectedWalkTrace old.jungle current.jungle state.headers strict moved) +
        clearWalkInspectionWork walks ≤ (moved.length + nA) * jungleDepth old.jungle old.vertices ∧
      initial.records.length ≤ nA := by
  dsimp only
  obtain ⟨walks, run, clearing, writes⟩ := maintained_rehang_clearing_work old current oldRegistered oldUnique state forest moved uniqueMoved
  have affectedWork := affectedWalkTrace_cost_le_moved_old_depth old.jungle current.jungle state.headers
    (maintained_strict_headers old oldRegistered oldUnique state forest)
    (maintained_old_nested_headers old oldRegistered oldUnique state forest) old.vertices moved oldRegistered
  refine ⟨walks, run, ?_, writes⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add affectedWork clearing

/-- Old traversal depth need not be silently identified with current
depth. Complete source-set cardinalities bound ALL phase-zero header walk
charges by2*n_current^2, independently of their old/current depth ratio. -/
theorem maintained_rehang_preparation_work_le_current_vertex_square (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (uniqueMoved : moved.Nodup) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let nA := if affected = [] then moved.length else old.vertices.length
    ∃ walks, ClearPassWorkRun old.jungle current.jungle state.headers strict affected
        (clearingVertices old.vertices moved affected) emptyOverlay initial walks ∧
      affectedWalkInspectionWork (affectedWalkTrace old.jungle current.jungle state.headers strict moved) +
        clearWalkInspectionWork walks ≤ 2 * current.vertices.length * current.vertices.length ∧
      initial.records.length ≤ nA := by
  dsimp only
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  obtain ⟨walks, run, budget, writes⟩ := maintained_rehang_preparation_old_work old current oldRegistered oldUnique state forest moved uniqueMoved
  have movedCount := List.Nodup.length_le_of_subset uniqueMoved (fun node _ => oldRegistered node)
  have oldCount := List.Nodup.length_le_of_subset oldUnique (fun node _ => registered node)
  have clearingCount : (if affected = [] then moved.length else old.vertices.length) ≤ old.vertices.length := by
    split
    · exact movedCount
    · exact Nat.le_refl _
  have sourceCount : moved.length + (if affected = [] then moved.length else old.vertices.length) ≤ 2 * current.vertices.length := by
    omega
  have depthCount := Nat.le_trans (jungleDepth_le_vertex_count old.jungle old.vertices oldRegistered) oldCount
  exact ⟨walks, run, Nat.le_trans budget (Nat.mul_le_mul sourceCount depthCount), writes⟩

/-- The SAME prepared overlay's subsequent queries instead use CURRENT
structural depth. Old R1 and D2 derive proper current links internally. -/
theorem maintained_rehang_prepared_current_query_depth (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) (source head : V) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∃ steps, ClimbRun current.jungle (effectiveHeaders state.headers initial.heads) head source
        (findLoopHeadOverlay current.jungle state.headers initial.heads
          (properEffective_strict current.jungle state.headers initial proper) source head) steps ∧
      steps + 1 ≤ jungleDepth current.jungle current.vertices := by
  dsimp only
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  have proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  exact overlay_findLoopHead_depth_bound current registered state.headers initial proper source head

end LNF.Reducible
