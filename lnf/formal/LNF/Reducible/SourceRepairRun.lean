module

public import LNF.Reducible.SourceCollectRun
public import LNF.Reducible.StructuralRepairBody

public section

/-! Source-ordered collector charges at the SAME dynamic repair query.
All graph/DFS/header/lift reads use repairCollection's frozen before-overlay.
No accepted whole repair, current HU, desired family or cost is supplied. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem sourceRepairRun_seed_validation (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true) :
    (sourceSeedScan (repairCollection I headers overlay proper head) seeds).2 = true := by
  apply (sourceSeedScan_all_iff _ seeds).mpr
  intro key present
  exact repair_seed_allowed I headers overlay proper head key ((seedRepresentation key).mp present)

theorem sourceRepairRun_inDegree (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V) :
    incomingDegree (repairCollection I headers overlay proper head) = inDegree I := rfl

theorem sourceRepairRun_seed_count (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    (seeds : List V) (unique : seeds.Nodup)
    (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true) :
    seeds.length ≤ inDegree I head := by
  have contained : seeds ⊆ (I.vertices.filter (fun source => I.edge source head)).map
      (fun source => repairQuery I headers overlay proper head source) := by
    intro key present
    obtain ⟨source, registered, edge, _, lifted, _, _⟩ :=
      (repairSeeds_iff I headers overlay proper head key).mp ((seedRepresentation key).mp present)
    exact List.mem_map.mpr ⟨source, List.mem_filter.mpr ⟨registered, edge⟩, lifted⟩
  have bound := List.Nodup.length_le_of_subset unique contained
  simpa only [inDegree, List.length_map] using bound

theorem sourceRepairRun_seed_scanned (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) (head : V)
    (seeds : List V) (unique : seeds.Nodup)
    (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true) :
    (sourceSeedScan (repairCollection I headers overlay proper head) seeds).1.length ≤ inDegree I head :=
  Nat.le_trans (sourceSeedScan_length _ seeds)
    (sourceRepairRun_seed_count I headers overlay proper head seeds unique seedRepresentation)

theorem sourceRepairRun_scanned_degree (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup) (seeds : List V)
    (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun (repairCollection I headers overlay proper head) incoming seeds pops rows result) :
    sourceScannedSlots rows ≤ vertexWeightSum (inDegree I) (repairStructuralBody I headers overlay proper head) :=
  sourceCollectRun_scanned_structural _ registered incoming representation unique seeds seedRepresentation run

theorem sourceRepairRun_enqueue_degree (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup) (seeds : List V)
    (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun (repairCollection I headers overlay proper head) incoming seeds pops rows result) :
    sourceEnqueueAttempts rows ≤ vertexWeightSum (inDegree I) (repairStructuralBody I headers overlay proper head) :=
  sourceCollectRun_enqueue_structural _ registered incoming representation unique seeds seedRepresentation run

theorem sourceRepairRun_pop_degree (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ key, key ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun (repairCollection I headers overlay proper head) incoming seeds pops rows result) :
    pops.length ≤ vertexWeightSum (inDegree I) (repairStructuralBody I headers overlay proper head) := by
  have popsBound := sourceCollectRun_structural_weight _ registered incoming representation seeds seedRepresentation run (fun _ => 1)
  rw [vertexWeightSum_one, vertexWeightSum_one] at popsBound
  have degreeBound := vertexWeightSum_mono (fun _ => 1) (inDegree I)
    (repairStructuralBody I headers overlay proper head) (by
      intro key included
      obtain ⟨ancestor, different⟩ := repairStructuralBody_proper_descendants I registered headers overlay proper head key included
      exact proper_descendant_inDegree_positive I valid registered head key ancestor different)
  rw [vertexWeightSum_one] at degreeBound
  exact Nat.le_trans popsBound degreeBound

theorem sourceRepairRun_body_operations (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ key, key ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup) (seeds : List V)
    (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun (repairCollection I headers overlay proper head) incoming seeds pops rows result) :
    pops.length + sourceScannedSlots rows + sourceEnqueueAttempts rows ≤
      3 * vertexWeightSum (inDegree I) (repairStructuralBody I headers overlay proper head) := by
  have popsBound := sourceRepairRun_pop_degree I valid registered headers overlay proper head incoming representation seeds seedRepresentation run
  have scanned := sourceRepairRun_scanned_degree I registered headers overlay proper head incoming representation unique seeds seedRepresentation run
  have queued := sourceRepairRun_enqueue_degree I registered headers overlay proper head incoming representation unique seeds seedRepresentation run
  omega

theorem sourceRepairRun_preserves_proper (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (seeds : List V) (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true)
    {pops : List V} {rows : List (V × List V × List V)} {result : Option (List V)}
    (run : SourceCollectRun (repairCollection I headers overlay proper head) incoming seeds pops rows result)
    (body : List V) (success : result = some body) :
    ProperEffective I.jungle headers (writeBody overlay head body) := by
  intro key target link
  by_cases included : key ∈ body
  · rw [effectiveHeaders, body_write_member overlay head body key included] at link
    have equal : head = target := Option.some.inj link
    subst target
    have inEnvelope := (sourceCollectRun_success_structural_members _ registered incoming representation seeds seedRepresentation run body success key).mp included
    exact repairStructuralBody_proper_descendants I registered headers overlay proper head key inEnvelope
  · rw [effectiveHeaders, body_write_frame overlay head body key included] at link
    exact proper key target link

end LNF.Reducible
