module
public import LoopFactors
public import RootExitGraphRelabelingAction

@[expose] public section

/-!
Literal unrestricted graph families for the earlier OEIS submissions.

These predicates impose reachability and, where stated, endpoint degree
conditions. They do not impose HU reducibility. The results below supply
isomorphism/relabeling stability, endpoint uniqueness and singleton
boundaries only: no counting recurrence, cycle-index evaluator or Python
execution is certified by this file.

A396110 uses `oeisBaselineSimpleRooted`; A396136 and A398207 use `oeisBaselineSimpleEntryExit`.
A396854 uses `oeisBaselineRooted`; A398256 uses `oeisBaselineEntryExit`; A398257 uses `oeisBaselineSourceSink`.
The entry/exit predicates allow equal endpoints; the public families use
distinct endpoints when n >= 2 and coincident endpoints when n = 1.
-/

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

/-- A distinguished entry reaches every vertex; incoming arcs are allowed. -/
def oeisBaselineRooted (E : V → V → Prop) (root : V) : Prop := Flow E root

/-- Every vertex reaches the distinguished exit; outgoing arcs are allowed. -/
def oeisBaselineCoreachable (E : V → V → Prop) (exit : V) : Prop := ∀ vertex, Reach E vertex exit

def oeisBaselineEntryExit (E : V → V → Prop) (root exit : V) : Prop :=
  oeisBaselineRooted E root ∧ oeisBaselineCoreachable E exit

/-- A structural global source has no incoming arc, including no self-loop. -/
def oeisBaselineGlobalSource (E : V → V → Prop) (root : V) : Prop := Source E root ∧ oeisBaselineRooted E root

/-- A structural global sink has no outgoing arc, including no self-loop. -/
def oeisBaselineGlobalSink (E : V → V → Prop) (exit : V) : Prop := Sink E exit ∧ oeisBaselineCoreachable E exit

def oeisBaselineSourceSink (E : V → V → Prop) (root exit : V) : Prop :=
  oeisBaselineGlobalSource E root ∧ oeisBaselineGlobalSink E exit

def oeisBaselineSimpleRooted (E : V → V → Prop) (root : V) : Prop := Loopless E ∧ oeisBaselineRooted E root

def oeisBaselineSimpleEntryExit (E : V → V → Prop) (root exit : V) : Prop :=
  Loopless E ∧ oeisBaselineEntryExit E root exit

theorem oeis_baseline_rooted_isomorphism_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {root : V} : oeisBaselineRooted E root ↔ oeisBaselineRooted F (iso.forward root) := by
  constructor
  · exact iso_flow iso
  · intro rooted
    have old := iso_flow iso.symm rooted
    change Flow E root
    simpa only [GraphIso.symm, iso.left_inverse] using old

theorem oeis_baseline_coreachable_isomorphism_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {exit : V} :
    oeisBaselineCoreachable E exit ↔ oeisBaselineCoreachable F (iso.forward exit) := by
  constructor
  · intro coreachable vertex
    have moved := (iso_reach_iff iso).mp (coreachable (iso.backward vertex))
    simpa only [iso.right_inverse] using moved
  · intro coreachable vertex
    exact (iso_reach_iff iso).mpr (coreachable (iso.forward vertex))

theorem oeis_baseline_source_isomorphism_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {root : V} : Source E root ↔ Source F (iso.forward root) := by
  constructor
  · exact graph_iso_source iso
  · intro source vertex edge
    exact source (iso.forward vertex) ((iso.edge_iff vertex root).mp edge)

theorem oeis_baseline_sink_isomorphism_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {exit : V} : Sink E exit ↔ Sink F (iso.forward exit) := by
  constructor
  · exact graph_iso_sink iso
  · intro sink vertex edge
    exact sink (iso.forward vertex) ((iso.edge_iff exit vertex).mp edge)

theorem oeis_baseline_loopless_isomorphism_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) : Loopless E ↔ Loopless F := by
  constructor
  · intro loopless vertex edge
    exact loopless (iso.backward vertex) ((iso.symm.edge_iff vertex vertex).mp edge)
  · intro loopless vertex edge
    exact loopless (iso.forward vertex) ((iso.edge_iff vertex vertex).mp edge)

theorem oeis_baseline_entry_exit_isomorphism_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {root exit : V} :
    oeisBaselineEntryExit E root exit ↔ oeisBaselineEntryExit F (iso.forward root) (iso.forward exit) :=
  and_congr (oeis_baseline_rooted_isomorphism_iff iso) (oeis_baseline_coreachable_isomorphism_iff iso)

theorem oeis_baseline_global_source_isomorphism_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {root : V} :
    oeisBaselineGlobalSource E root ↔ oeisBaselineGlobalSource F (iso.forward root) :=
  and_congr (oeis_baseline_source_isomorphism_iff iso) (oeis_baseline_rooted_isomorphism_iff iso)

theorem oeis_baseline_global_sink_isomorphism_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {exit : V} :
    oeisBaselineGlobalSink E exit ↔ oeisBaselineGlobalSink F (iso.forward exit) :=
  and_congr (oeis_baseline_sink_isomorphism_iff iso) (oeis_baseline_coreachable_isomorphism_iff iso)

theorem oeis_baseline_source_sink_isomorphism_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {root exit : V} :
    oeisBaselineSourceSink E root exit ↔ oeisBaselineSourceSink F (iso.forward root) (iso.forward exit) :=
  and_congr (oeis_baseline_global_source_isomorphism_iff iso) (oeis_baseline_global_sink_isomorphism_iff iso)

theorem oeis_baseline_simple_rooted_isomorphism_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {root : V} :
    oeisBaselineSimpleRooted E root ↔ oeisBaselineSimpleRooted F (iso.forward root) :=
  and_congr (oeis_baseline_loopless_isomorphism_iff iso) (oeis_baseline_rooted_isomorphism_iff iso)

theorem oeis_baseline_simple_entry_exit_isomorphism_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {root exit : V} :
    oeisBaselineSimpleEntryExit E root exit ↔ oeisBaselineSimpleEntryExit F (iso.forward root) (iso.forward exit) :=
  and_congr (oeis_baseline_loopless_isomorphism_iff iso) (oeis_baseline_entry_exit_isomorphism_iff iso)

theorem oeis_baseline_rooted_relabeling_stable (root : V) :
    RootedRelabelingStable root (fun edges => oeisBaselineRooted edges root) := by
  intro labels edges rooted
  have moved := (oeis_baseline_rooted_isomorphism_iff (transportedRelationIso labels.val edges)).mp rooted
  change oeisBaselineRooted (transportedRelation labels.val edges) (labels.val.forward root) at moved
  simpa only [labels.property] using moved

theorem oeis_baseline_simple_rooted_relabeling_stable (root : V) :
    RootedRelabelingStable root (fun edges => oeisBaselineSimpleRooted edges root) := by
  intro labels edges rooted
  have moved := (oeis_baseline_simple_rooted_isomorphism_iff (transportedRelationIso labels.val edges)).mp rooted
  change oeisBaselineSimpleRooted (transportedRelation labels.val edges) (labels.val.forward root) at moved
  simpa only [labels.property] using moved

theorem oeis_baseline_entry_exit_relabeling_stable (root exit : V) :
    RootExitRelabelingStable root exit (fun edges => oeisBaselineEntryExit edges root exit) := by
  intro labels edges entryExit
  have moved := (oeis_baseline_entry_exit_isomorphism_iff (transportedRelationIso labels.val edges)).mp entryExit
  change oeisBaselineEntryExit (transportedRelation labels.val edges)
    (labels.val.forward root) (labels.val.forward exit) at moved
  simpa only [labels.property.1, labels.property.2] using moved

theorem oeis_baseline_simple_entry_exit_relabeling_stable (root exit : V) :
    RootExitRelabelingStable root exit (fun edges => oeisBaselineSimpleEntryExit edges root exit) := by
  intro labels edges entryExit
  have moved := (oeis_baseline_simple_entry_exit_isomorphism_iff (transportedRelationIso labels.val edges)).mp entryExit
  change oeisBaselineSimpleEntryExit (transportedRelation labels.val edges)
    (labels.val.forward root) (labels.val.forward exit) at moved
  simpa only [labels.property.1, labels.property.2] using moved

theorem oeis_baseline_source_sink_relabeling_stable (root exit : V) :
    RootExitRelabelingStable root exit (fun edges => oeisBaselineSourceSink edges root exit) := by
  intro labels edges sourceSink
  have moved := (oeis_baseline_source_sink_isomorphism_iff (transportedRelationIso labels.val edges)).mp sourceSink
  change oeisBaselineSourceSink (transportedRelation labels.val edges)
    (labels.val.forward root) (labels.val.forward exit) at moved
  simpa only [labels.property.1, labels.property.2] using moved

theorem oeis_baseline_global_source_unique {E : V → V → Prop} {first second : V}
    (firstSource : oeisBaselineGlobalSource E first) (secondSource : oeisBaselineGlobalSource E second) : first = second :=
  source_reach_only secondSource.1 (firstSource.2 second)

theorem oeis_baseline_global_sink_unique {E : V → V → Prop} {first second : V}
    (firstSink : oeisBaselineGlobalSink E first) (secondSink : oeisBaselineGlobalSink E second) : first = second :=
  (reach_from_sink_eq firstSink.1 (secondSink.2 first)).symm

/-- A structural source and sink can coincide only on a singleton universe. -/
theorem oeis_baseline_source_sink_coincident_singleton {E : V → V → Prop} {root : V}
    (sourceSink : oeisBaselineSourceSink E root root) : ∀ vertex, vertex = root :=
  fun vertex => source_reach_only sourceSink.1.1 (sourceSink.2.2 vertex)

theorem oeis_baseline_singleton_rooted (E : V → V → Prop) (root : V)
    (singleton : ∀ vertex, vertex = root) : oeisBaselineRooted E root := by
  intro vertex
  rw [singleton vertex]
  exact Reach.refl

theorem oeis_baseline_singleton_coreachable (E : V → V → Prop) (root : V)
    (singleton : ∀ vertex, vertex = root) : oeisBaselineCoreachable E root := by
  intro vertex
  rw [singleton vertex]
  exact Reach.refl

theorem oeis_baseline_singleton_entry_exit (E : V → V → Prop) (root : V)
    (singleton : ∀ vertex, vertex = root) : oeisBaselineEntryExit E root root :=
  ⟨oeis_baseline_singleton_rooted E root singleton, oeis_baseline_singleton_coreachable E root singleton⟩

/-- On one vertex an unrestricted relation is determined by its self-loop. -/
theorem oeis_baseline_singleton_relation_eq (E : V → V → Prop) (root : V)
    (singleton : ∀ vertex, vertex = root) : E = fun _ _ => E root root := by
  funext first second
  rw [singleton first, singleton second]

theorem oeis_baseline_singleton_loopless_iff (E : V → V → Prop) (root : V)
    (singleton : ∀ vertex, vertex = root) : Loopless E ↔ ¬ E root root := by
  constructor
  · exact fun loopless => loopless root
  · intro noLoop vertex
    rw [singleton vertex]
    exact noLoop

theorem oeis_baseline_singleton_simple_rooted_iff (E : V → V → Prop) (root : V)
    (singleton : ∀ vertex, vertex = root) : oeisBaselineSimpleRooted E root ↔ ¬ E root root :=
  ⟨fun rooted => rooted.1 root,
    fun noLoop => ⟨(oeis_baseline_singleton_loopless_iff E root singleton).mpr noLoop,
      oeis_baseline_singleton_rooted E root singleton⟩⟩

theorem oeis_baseline_singleton_simple_entry_exit_iff (E : V → V → Prop) (root : V)
    (singleton : ∀ vertex, vertex = root) : oeisBaselineSimpleEntryExit E root root ↔ ¬ E root root :=
  ⟨fun entryExit => entryExit.1 root,
    fun noLoop => ⟨(oeis_baseline_singleton_loopless_iff E root singleton).mpr noLoop,
      oeis_baseline_singleton_entry_exit E root singleton⟩⟩

theorem oeis_baseline_singleton_global_source_iff (E : V → V → Prop) (root : V)
    (singleton : ∀ vertex, vertex = root) : oeisBaselineGlobalSource E root ↔ ¬ E root root := by
  constructor
  · exact fun source => source.1 root
  · intro noLoop
    refine ⟨?_, oeis_baseline_singleton_rooted E root singleton⟩
    intro vertex
    rw [singleton vertex]
    exact noLoop

theorem oeis_baseline_singleton_global_sink_iff (E : V → V → Prop) (root : V)
    (singleton : ∀ vertex, vertex = root) : oeisBaselineGlobalSink E root ↔ ¬ E root root := by
  constructor
  · exact fun sink => sink.1 root
  · intro noLoop
    refine ⟨?_, oeis_baseline_singleton_coreachable E root singleton⟩
    intro vertex
    rw [singleton vertex]
    exact noLoop

theorem oeis_baseline_singleton_source_sink_iff (E : V → V → Prop) (root : V)
    (singleton : ∀ vertex, vertex = root) : oeisBaselineSourceSink E root root ↔ ¬ E root root := by
  constructor
  · exact fun sourceSink => sourceSink.1.1 root
  · intro noLoop
    exact ⟨(oeis_baseline_singleton_global_source_iff E root singleton).mpr noLoop,
      (oeis_baseline_singleton_global_sink_iff E root singleton).mpr noLoop⟩

end ReducibleFlow.Formal

