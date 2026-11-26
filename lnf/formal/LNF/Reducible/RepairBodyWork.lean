module

public import LNF.Reducible.BodyIncidence
public import LNF.Reducible.Provenance

public section

/-!
Weighted body-scan bounds tied to the ACTUAL successful repair program.
Record scheduling, body Nodup and subtree containment are derived from
the literal repairStages execution and existing validated provenance.
The full computed rehangStages/rehangRepair callers derive all those facts.
Rejected-collector partial work and physical operation charging remain separate.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

/-- Every completed capture adds its header at this precise candidate position. -/
theorem repairStages_real_heads_sublist (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (initial : Overlay V)
    (proper : ProperEffective I.jungle headers initial) {result : Overlay V}
    (success : repairStages I registered headers candidates initial proper = some result) :
    (realRecordHeads result.records).Sublist (realRecordHeads initial.records ++ candidates) := by
  induction candidates generalizing initial with
  | nil =>
    have same : initial = result := Option.some.inj success
    subst result
    simpa only [List.append_nil] using List.Sublist.refl (realRecordHeads initial.records)
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers initial proper head) = true
    · cases collected : collectValidate (dynamicCollection I headers initial proper head (repairSeeds I headers initial proper head)) with
      | none =>
        rw [repairStages_rejected I registered headers head rest initial proper seeded collected] at success
        contradiction
      | some body =>
        have continued : repairStages I registered headers rest (writeBody initial head body)
            (dynamic_collect_preserves_proper I registered headers initial proper head collected) = some result := by
          rwa [repairStages_collected I registered headers head rest initial proper seeded body collected] at success
        have schedule := ih _ _ continued
        simpa only [realRecordHeads_writeBody, List.append_assoc, List.singleton_append] using schedule
    · have continued : repairStages I registered headers rest initial proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact (ih initial proper continued).trans
        ((List.Sublist.refl (realRecordHeads initial.records)).append
          (List.Sublist.cons head (List.Sublist.refl rest)))

theorem validatedRealRecords_body_properties (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (validated : ValidatedRealRecords I headers overlay)
    (head : V) (body : List V) (recorded : (some head, body) ∈ overlay.records) :
    body.Nodup ∧ ∀ node, node ∈ body → I.jungle.Anc head node := by
  obtain ⟨before, proper, _, collected⟩ := validated head body recorded
  refine ⟨(collected_body_single_pop _ registered collected).1, ?_⟩
  intro node member
  have allowed := collected_body_allowed _ registered collected member
  have interval : intervalAncestor I.jungle head node := of_decide_eq_true allowed
  exact (ancestor_iff_interval I.jungle head node).mpr interval

/-- Body safety and the chronological schedule are conclusions of the run. -/
theorem repairStages_body_cost_facts (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (initial : Overlay V)
    (proper : ProperEffective I.jungle headers initial)
    (liftOnly : ∀ record, record ∈ initial.records → record.1 = none) {result : Overlay V}
    (success : repairStages I registered headers candidates initial proper = some result) :
    (realRecordHeads result.records).Sublist candidates ∧
      ∀ head body, (some head, body) ∈ result.records →
        body.Nodup ∧ ∀ node, node ∈ body → I.jungle.Anc head node := by
  have schedule := repairStages_real_heads_sublist I registered headers candidates initial proper success
  rw [realRecordHeads_lift_only initial.records liftOnly, List.nil_append] at schedule
  have validated := (repairStages_provenance I registered headers candidates initial initial proper
    (lastWriteExact_initial initial liftOnly) (validatedRealRecords_lift_only I headers initial liftOnly) success).2
  exact ⟨schedule, validatedRealRecords_body_properties I registered headers result validated⟩

theorem repairStages_body_incidence_le_twice_depth (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V) (first second : List V)
    (uniqueFirst : first.Nodup) (uniqueSecond : second.Nodup) (initial : Overlay V)
    (proper : ProperEffective I.jungle headers initial)
    (liftOnly : ∀ record, record ∈ initial.records → record.1 = none) {result : Overlay V}
    (success : repairStages I registered headers (first ++ second) initial proper = some result) (node : V) :
    bodyIncidence result.records node ≤ 2 * parentDepth I.jungle (some node) := by
  have facts := repairStages_body_cost_facts I registered headers (first ++ second) initial proper liftOnly success
  exact bodyIncidence_le_twice_depth I.jungle result.records first second uniqueFirst uniqueSecond facts.1
    (fun head body recorded => (facts.2 head body recorded).2) node

/-- Corrected closure degree bound, with repeated headed record occurrences retained. -/
theorem repairStages_body_degree_le_twice_depth_edges (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V) (first second : List V)
    (uniqueFirst : first.Nodup) (uniqueSecond : second.Nodup) (initial : Overlay V)
    (proper : ProperEffective I.jungle headers initial)
    (liftOnly : ∀ record, record ∈ initial.records → record.1 = none) {result : Overlay V}
    (success : repairStages I registered headers (first ++ second) initial proper = some result) :
    closureRecordWork (inDegree I) result.records ≤ 2 * edgeCount I * jungleDepth I.jungle I.vertices := by
  have facts := repairStages_body_cost_facts I registered headers (first ++ second) initial proper liftOnly success
  exact closureRecordWork_le_twice_depth_weight I.jungle (inDegree I) result.records I.vertices first second
    registered uniqueFirst uniqueSecond facts.1
    (fun head body recorded => (facts.2 head body recorded).1)
    (fun head body recorded => (facts.2 head body recorded).2)

/-- Entire actual clear/recompute/root-walk rehang stages, not an assumed body family. -/
theorem rehangStages_body_degree_le_twice_depth_edges (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    closureRecordWork (inDegree current) result.records ≤
      2 * edgeCount current * jungleDepth current.jungle current.vertices := by
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let first := recomputeCandidates current.jungle old.vertices moved affected
  let second := reattachmentCandidates current.jungle old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  have proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  change repairStages current registered state.headers (first ++ second) initial proper = some result at success
  exact repairStages_body_degree_le_twice_depth_edges current registered state.headers first second
    (recomputeCandidates_nodup current.jungle old.vertices moved affected oldUnique)
    (reattachmentCandidates_nodup current.jungle old.vertices moved) initial proper
    (clearing_records_lift_only old.jungle current.jungle state.headers strict old.vertices moved affected) success

/-- The public actual rehangRepair result inherits the same recorded-work bound. -/
theorem rehangRepair_body_degree_le_twice_depth_edges (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    closureRecordWork (inDegree current) result.overlay.records ≤
      2 * edgeCount current * jungleDepth current.jungle current.vertices := by
  obtain ⟨overlay, executed, same, _⟩ :=
    rehangRepair_result old current oldRegistered oldUnique registered state forest moved region parents success
  rw [same]
  exact rehangStages_body_degree_le_twice_depth_edges old current oldRegistered oldUnique registered state forest
    moved region parents executed



omit [DecidableEq V] in
/-- A proper descendant has a REAL current tree predecessor, so its
in-degree is at least one. Virtual-root arcs are never counted. -/
theorem proper_descendant_inDegree_positive (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (head node : V)
    (ancestor : I.jungle.Anc head node) (different : head ≠ node) :
    1 ≤ inDegree I node := by
  obtain ⟨parent, link, _⟩ := real_ancestor_step I.jungle head node different ancestor
  have real : I.edge parent node = true := valid.realTree parent node link
  have included : parent ∈ I.vertices.filter (fun source => I.edge source node) :=
    List.mem_filter.mpr ⟨registered parent, real⟩
  have positive := List.length_pos_of_mem included
  exact positive

theorem validatedRealRecord_body_length_le_degree (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (validated : ValidatedRealRecords I headers overlay) (head : V) (body : List V)
    (recorded : (some head, body) ∈ overlay.records) : body.length ≤ degreeWork I body := by
  obtain ⟨before, proper, _, collected⟩ := validated head body recorded
  have excluded := collected_body_excludes_head _ registered (repairSeeds_excludes_head I headers before proper head) collected
  have properties := validatedRealRecords_body_properties I registered headers overlay validated head body recorded
  have bound := vertexWeightSum_mono (fun _ => 1) (inDegree I) body (by
    intro node member
    apply proper_descendant_inDegree_positive I valid registered head node (properties.2 node member)
    intro same
    subst node
    exact excluded member)
  rw [vertexWeightSum_one] at bound
  exact bound

theorem validatedRealRecords_pop_work_le_degrees (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (validated : ValidatedRealRecords I headers overlay) :
    closureRecordWork (fun _ => 1) overlay.records ≤ closureRecordWork (inDegree I) overlay.records := by
  apply vertexWeightSum_mono
  rintro ⟨head, body⟩ recorded
  cases head with
  | none => exact Nat.le_refl _
  | some head =>
    rw [vertexWeightSum_one]
    exact validatedRealRecord_body_length_le_degree I valid registered headers overlay validated head body recorded

/-- Actual successful body pops/writes are covered by the same 2md
real-adjacency budget, rather than a separate unproved unit-cost assumption. -/
theorem rehangStages_body_pop_work_le_twice_depth_edges (old current : CollapseInputs V)
    (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    closureRecordWork (fun _ => 1) result.records ≤
      2 * edgeCount current * jungleDepth current.jungle current.vertices := by
  have validated := (rehangStages_provenance old current oldRegistered oldUnique registered state forest moved region parents result success).2
  exact Nat.le_trans (validatedRealRecords_pop_work_le_degrees current valid registered state.headers result validated)
    (rehangStages_body_degree_le_twice_depth_edges old current oldRegistered oldUnique registered state forest moved region parents success)

theorem rehangRepair_body_pop_work_le_twice_depth_edges (old current : CollapseInputs V)
    (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    closureRecordWork (fun _ => 1) result.overlay.records ≤
      2 * edgeCount current * jungleDepth current.jungle current.vertices := by
  obtain ⟨overlay, executed, same, _⟩ :=
    rehangRepair_result old current oldRegistered oldUnique registered state forest moved region parents success
  rw [same]
  exact rehangStages_body_pop_work_le_twice_depth_edges old current valid oldRegistered oldUnique registered state forest
    moved region parents executed

end LNF.Reducible
