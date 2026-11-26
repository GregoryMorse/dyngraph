module
public import SelectedCounting

@[expose] public section

/-! The labeled loop identities, on the actual graph families. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem graph_family_finite (vertices : FiniteListing V) (Q : (V → V → Prop) → Prop) :
    Nonempty (FiniteListing {E // Q E}) :=
  ⟨subtypeListing (relationListing vertices.elements vertices.complete) Q⟩

noncomputable def labeledCount (vertices : FiniteListing V) (Q : (V → V → Prop) → Prop) : Nat :=
  finiteCardinality (graph_family_finite vertices Q)

noncomputable def simpleLabeledCount (vertices : FiniteListing V)
    (Q : (V → V → Prop) → Prop) : Nat := finiteCardinality (core_family_finite vertices Q)

theorem loop_property_factor (vertices : FiniteListing V) (Q : (V → V → Prop) → Prop)
    (forbidden : V → Prop)
    (invariance : ∀ E, Q E ↔ Q (withoutLoops E) ∧ ∀ v, forbidden v → ¬ E v v) :
    labeledCount vertices Q = simpleLabeledCount vertices Q *
      2 ^ (allowedLoopListing vertices forbidden).elements.length := by
  let f : {E // Q E} → LoopFiber Q forbidden :=
    fun graph => ⟨graph.val, (invariance graph.val).mp graph.property⟩
  let g : LoopFiber Q forbidden → {E // Q E} :=
    fun graph => ⟨graph.val, (invariance graph.val).mpr graph.property⟩
  have left : ∀ graph, g (f graph) = graph := fun _ => Subtype.ext rfl
  have right : ∀ graph, f (g graph) = graph := fun _ => Subtype.ext rfl
  rw [labeledCount, cardinality_bijection (graph_family_finite vertices Q)
    (loop_fiber_finite vertices Q forbidden) f g left right]
  exact free_loop_factor vertices Q forbidden

def RootedReducible (root : V) (E : V → V → Prop) : Prop :=
  Flow E root ∧ T1T2Collapse E root

theorem rooted_withoutLoops_iff (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (root : V) (E : V → V → Prop) :
    RootedReducible root E ↔ RootedReducible root (withoutLoops E) := by
  constructor
  · intro graph
    exact ⟨flow_withoutLoops_iff.mpr graph.1,
      (collapse_withoutLoops_iff vertices complete graph.1).mpr graph.2⟩
  · intro graph
    have flow := flow_withoutLoops_iff.mp graph.1
    exact ⟨flow, (collapse_withoutLoops_iff vertices complete flow).mp graph.2⟩

theorem labeled_unrestricted_loop_factor (n : Nat) (Q : (Fin n → Fin n → Prop) → Prop)
    (invariance : ∀ E, Q E ↔ Q (withoutLoops E)) :
    labeledCount (finListing n) Q = simpleLabeledCount (finListing n) Q * 2 ^ n := by
  have factor := loop_property_factor (finListing n) Q (fun _ => False) (by
    intro E
    exact ⟨fun h => ⟨(invariance E).mp h, fun _ empty => False.elim empty⟩,
      fun h => (invariance E).mpr h.1⟩)
  rw [allowed_none_length] at factor
  simpa only [finListing, List.length_finRange] using factor

theorem labeled_reducible_loop_factor {n : Nat} (root : Fin n) :
    labeledCount (finListing n) (RootedReducible root) =
      simpleLabeledCount (finListing n) (RootedReducible root) * 2 ^ n :=
  labeled_unrestricted_loop_factor n _
    (rooted_withoutLoops_iff (List.finRange n) (fun _ => by simp) root)

def RootedSource (root : V) (E : V → V → Prop) : Prop :=
  RootedReducible root E ∧ Source E root

theorem source_loop_invariance (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (root : V) (E : V → V → Prop) :
    RootedSource root E ↔ RootedSource root (withoutLoops E) ∧
      ∀ v, v = root → ¬ E v v := by
  constructor
  · intro graph
    have source := source_withoutLoops_iff.mp graph.2
    exact ⟨⟨(rooted_withoutLoops_iff vertices complete root E).mp graph.1, source.1⟩,
      fun _ eq => eq ▸ source.2⟩
  · intro ⟨core, noLoops⟩
    exact ⟨(rooted_withoutLoops_iff vertices complete root E).mpr core.1,
      source_withoutLoops_iff.mpr ⟨core.2, noLoops root rfl⟩⟩

theorem labeled_source_loop_factor {n : Nat} (root : Fin n) :
    labeledCount (finListing n) (RootedSource root) =
      simpleLabeledCount (finListing n) (RootedSource root) * 2 ^ (n - 1) := by
  have factor := loop_property_factor (finListing n) (RootedSource root) (fun v => v = root)
    (source_loop_invariance (List.finRange n) (fun _ => by simp) root)
  rw [allowed_one_length] at factor
  simpa only [finListing, List.length_finRange] using factor

def RootedSourceSink (root sink : V) (E : V → V → Prop) : Prop :=
  RootedReducible root E ∧ Source E root ∧ Sink E sink ∧ ∀ v, Reach E v sink

theorem source_sink_loop_invariance (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (root sink : V) (E : V → V → Prop) :
    RootedSourceSink root sink E ↔ RootedSourceSink root sink (withoutLoops E) ∧
      ∀ v, v = root ∨ v = sink → ¬ E v v := by
  constructor
  · intro graph
    have source := source_withoutLoops_iff.mp graph.2.1
    have sinkData := sink_withoutLoops_iff.mp graph.2.2.1
    refine ⟨⟨(rooted_withoutLoops_iff vertices complete root E).mp graph.1,
      source.1, sinkData.1, fun v => reach_withoutLoops.mpr (graph.2.2.2 v)⟩, ?_⟩
    intro v member
    rcases member with eq | eq
    · subst v
      exact source.2
    · subst v
      exact sinkData.2
  · intro ⟨core, noLoops⟩
    exact ⟨(rooted_withoutLoops_iff vertices complete root E).mpr core.1,
      source_withoutLoops_iff.mpr ⟨core.2.1, noLoops root (Or.inl rfl)⟩,
      sink_withoutLoops_iff.mpr ⟨core.2.2.1, noLoops sink (Or.inr rfl)⟩,
      fun v => reach_withoutLoops.mp (core.2.2.2 v)⟩

theorem reach_from_sink_eq {E : V → V → Prop} {sink v : V}
    (noExit : Sink E sink) (path : Reach E sink v) : v = sink := by
  induction path with
  | refl => rfl
  | tail _ edge ih =>
      subst ih
      exact False.elim (noExit _ edge)

theorem source_sink_same_empty {n : Nat} (root : Fin n) (nonSingleton : n ≠ 1) :
    ∀ E, ¬ RootedSourceSink root root E := by
  intro E graph
  have two : 2 ≤ n := by have := root.isLt; omega
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have ar := reach_from_sink_eq graph.2.2.1 (graph.1.1 a)
  have br := reach_from_sink_eq graph.2.2.1 (graph.1.1 b)
  have contradiction := congrArg Fin.val (ar.trans br.symm)
  change 0 = 1 at contradiction
  omega

theorem labeled_source_sink_loop_factor {n : Nat} (root sink : Fin n) :
    labeledCount (finListing n) (RootedSourceSink root sink) =
      simpleLabeledCount (finListing n) (RootedSourceSink root sink) * 2 ^ (n - 2) := by
  classical
  by_cases different : root ≠ sink
  · have factor := loop_property_factor (finListing n) (RootedSourceSink root sink)
      (fun v => v = root ∨ v = sink)
      (source_sink_loop_invariance (List.finRange n) (fun _ => by simp) root sink)
    rw [allowed_two_length _ _ _ different] at factor
    simpa only [finListing, List.length_finRange] using factor
  · have same : root = sink := Classical.byContradiction different
    subst sink
    by_cases singleton : n = 1
    · have factor := loop_property_factor (finListing n) (RootedSourceSink root root)
        (fun v => v = root ∨ v = root)
        (source_sink_loop_invariance (List.finRange n) (fun _ => by simp) root root)
      have predicateEq : (fun v : Fin n => v = root ∨ v = root) = (fun v => v = root) := by
        funext v
        exact or_self (v = root)
      have sameLength := congrArg (fun P : Fin n → Prop =>
        (allowedLoopListing (finListing n) P).elements.length) predicateEq
      rw [sameLength, allowed_one_length] at factor
      simpa only [finListing, List.length_finRange, singleton] using factor
    · have empty := source_sink_same_empty root singleton
      have loopyZero := cardinality_empty (graph_family_finite (finListing n)
        (RootedSourceSink root root)) (fun graph => empty graph.val graph.property)
      have simpleZero := cardinality_empty (core_family_finite (finListing n)
        (RootedSourceSink root root)) (fun graph => empty graph.val graph.property.2)
      change finiteCardinality _ = finiteCardinality _ * _
      rw [loopyZero, simpleZero]
      simp

theorem entry_loopy_source_counts (vertices : FiniteListing V) (root : V) :
    simpleLabeledCount vertices (RootedReducible root) =
      labeledCount vertices (RootedSource root) := by
  let f : SimpleCoreFamily (RootedReducible root) → {E // RootedSource root E} := fun graph =>
    let encoded := encodeFamily vertices.elements vertices.complete root graph
    ⟨encoded.val, ⟨encoded.property.2.1, encoded.property.2.2⟩, encoded.property.1⟩
  let g : {E // RootedSource root E} → SimpleCoreFamily (RootedReducible root) := fun graph =>
    decodeFamily vertices.elements vertices.complete root
      ⟨graph.val, graph.property.2, graph.property.1.1, graph.property.1.2⟩
  have left : ∀ graph, g (f graph) = graph := by
    intro graph
    apply Subtype.ext
    exact decode_encode graph.property.1
  have right : ∀ graph, f (g graph) = graph := by
    intro graph
    apply Subtype.ext
    exact encode_decode graph.property.2
  exact cardinality_bijection (core_family_finite vertices (RootedReducible root))
    (graph_family_finite vertices (RootedSource root)) f g left right

/-- Manuscript R(n) = 2^(n-1) S(n), with the entry fixed and n >= 1
entailed by the existence of `root : Fin n`. -/
theorem labeled_entry_edge_factor {n : Nat} (root : Fin n) :
    simpleLabeledCount (finListing n) (RootedReducible root) =
      2 ^ (n - 1) * simpleLabeledCount (finListing n) (RootedSource root) := by
  rw [entry_loopy_source_counts, labeled_source_loop_factor]
  exact Nat.mul_comm _ _

end ReducibleFlow.Formal

