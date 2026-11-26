module
public import FlatMarkedReturnCoreCompletion
public import InducedGraph
public import GraphRelabeling

@[expose] public section

/-! Strongness after deleting the physical return uses the REMAINING vertex
carrier. Its exact obstruction is an unsaved only-R vertex in the actual
whole root-deleted DAG, not an isolated return on the original carrier. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

theorem flat_marked_return_remaining_source_iff (E : V → V → Prop) (r : V)
    (sink : Sink E r) (a : {v : V // v ≠ r}) :
    Source (inducedRelation E (fun v => v ≠ r)) a ↔ Source E a.val := by
  constructor
  · intro source b edge
    classical
    by_cases same : b = r
    · exact sink a.val (same ▸ edge)
    · exact source ⟨b, same⟩ edge
  · intro source b edge
    exact source b.val edge

theorem flat_marked_return_remaining_sink_iff (E : V → V → Prop) (r : V)
    (a : {v : V // v ≠ r}) :
    Sink (inducedRelation E (fun v => v ≠ r)) a ↔
      Sink E a.val ∨ OnlyOutputNeighbor E r a.val := by
  constructor
  · intro remaining
    classical
    by_cases sink : Sink E a.val
    · exact Or.inl sink
    · have edge : ∃ b, E a.val b := by
        apply Classical.byContradiction
        intro absent
        exact sink (fun b hit => absent ⟨b, hit⟩)
      obtain ⟨b, hit⟩ := edge
      have only : ∀ b, E a.val b → b = r := by
        intro b hit
        by_cases same : b = r
        · exact same
        · exact False.elim (remaining ⟨b, same⟩ hit)
      exact Or.inr ⟨only b hit ▸ hit, only⟩
  · rintro (sink | only) b edge
    · exact sink b.val edge
    · exact b.property (only.2 b.val edge)

def flatMarkedReturnRemainingLabels (r : V) :
    LabelIso (Option {v : V // v ≠ r}) {v : Option V // v ≠ some r} where
  forward v := match v with
    | none => ⟨none, by intro same; cases same⟩
    | some a => ⟨some a.val, fun same => a.property (Option.some.inj same)⟩
  backward v := match v with
    | ⟨none, _⟩ => none
    | ⟨some a, absent⟩ => some ⟨a, fun same => absent (congrArg some same)⟩
  left_inverse v := by cases v <;> rfl
  right_inverse v := by rcases v with ⟨v, absent⟩; cases v <;> rfl

def flatMarkedReturnRemainingGraphIso (E : V → V → Prop) (shoot drain : V → Prop) (r : V) :
    GraphIso (hubRelation (inducedRelation E (fun v => v ≠ r))
      (fun v => shoot v.val) (fun v => drain v.val))
      (inducedRelation (hubRelation E shoot drain) (fun v => v ≠ some r)) where
  forward := (flatMarkedReturnRemainingLabels r).forward
  backward := (flatMarkedReturnRemainingLabels r).backward
  left_inverse := (flatMarkedReturnRemainingLabels r).left_inverse
  right_inverse := (flatMarkedReturnRemainingLabels r).right_inverse
  edge_iff a b := by cases a <;> cases b <;> rfl

theorem flat_marked_hub_return_remaining_strong_iff (vertices : FiniteListing V)
    (E : V → V → Prop) (shoot drain : V → Prop) (r : V)
    (acyclic : Acyclic E) (strong : Strong (hubRelation E shoot drain)) (sink : Sink E r) :
    Strong (inducedRelation (hubRelation E shoot drain) (fun v => v ≠ some r)) ↔
      ∀ a, OnlyOutputNeighbor E r a → drain a := by
  let remaining := subtypeListing vertices (fun v => v ≠ r)
  let iso := flatMarkedReturnRemainingGraphIso E shoot drain r
  have inducedAcyclic : Acyclic (inducedRelation E (fun v => v ≠ r)) := by
    intro a b edge path
    exact acyclic a.val b.val edge (reach_map Subtype.val (fun _ _ edge => edge) path)
  have sourceCover := hub_strong_sources strong
  have sinkCover := hub_strong_sinks strong
  constructor
  · intro residual a only
    have different : a ≠ r := by
      intro same
      exact sink r (same ▸ only.1)
    have covered := hub_strong_sinks (graph_iso_strong iso.symm residual)
    exact covered ⟨a, different⟩ ((flat_marked_return_remaining_sink_iff E r ⟨a, different⟩).mpr (Or.inr only))
  · intro saved
    apply graph_iso_strong iso
    apply hub_covered_strong remaining inducedAcyclic
    · intro a source
      exact sourceCover a.val ((flat_marked_return_remaining_source_iff E r sink a).mp source)
    · intro a atSink
      rcases (flat_marked_return_remaining_sink_iff E r a).mp atSink with old | only
      · exact sinkCover a.val old
      · exact saved a.val only

theorem flat_marked_physical_return_remaining_strong_iff (vertices : FiniteListing V)
    (graph : FlatStrongGraph (Option V) none) (r : V)
    (onlyEntry : ∀ b, graph.val (some r) b ↔ b = none) :
    Strong (inducedRelation graph.val (fun v => v ≠ some r)) ↔
      ∀ a, OnlyOutputNeighbor (graphOldRelation graph) r a → graph.val (some a) none := by
  have sink : Sink (graphOldRelation graph) r := by
    intro b edge
    have same := (onlyEntry (some b)).mp edge
    cases same
  have modeled : Strong (hubRelation (graphOldRelation graph)
      (fun a => graph.val none (some a)) (fun a => graph.val (some a) none)) := by
    rw [graph_hub_reconstruction graph]
    exact graph.property.1
  have criterion := flat_marked_hub_return_remaining_strong_iff vertices (graphOldRelation graph)
    (fun a => graph.val none (some a)) (fun a => graph.val (some a) none) r
    (graph_old_relation_acyclic graph) modeled sink
  rw [graph_hub_reconstruction graph] at criterion
  exact criterion

theorem flat_marked_completed_return_core_remaining_strong_iff (vertices : FiniteListing V)
    (r : V) (code : FlatMarkedReturnCoreCode V r) (bits : FlatMarkedOnlyRBits code.1.val.val r) :
    Strong (inducedRelation (flatMarkedCompletedReturnCoreGraph vertices r code bits).val
      (fun v => v ≠ some r)) ↔ ∀ a, bits a := by
  rw [flat_marked_physical_return_remaining_strong_iff vertices
    (flatMarkedCompletedReturnCoreGraph vertices r code bits) r
    (flat_marked_completed_return_core_only_entry vertices r code bits)]
  constructor
  · intro covered a
    exact (flat_marked_completed_onlyR_return_iff vertices r code bits a).mp (covered a.val a.property)
  · intro covered a only
    exact (flat_marked_completed_onlyR_return_iff vertices r code bits ⟨a, only⟩).mpr (covered ⟨a, only⟩)

theorem flat_marked_entry_paths_avoid_return {E : V → V → Prop} {h r v : V}
    (onlyEntry : ∀ b, E r b → b = h)
    (path : Reach E h v) (remaining : v ≠ r) : Reach (deleteVertex E r) h v := by
  induction path with
  | refl => exact .refl
  | @tail a b before edge ih =>
    classical
    by_cases atReturn : a = r
    · have atEntry : b = h := onlyEntry b (atReturn ▸ edge)
      exact atEntry.symm ▸ Reach.refl
    · exact .tail (ih atReturn) ⟨atReturn, remaining, edge⟩

public theorem flatMarkedReturnFirstEdge {E : V → V → Prop} {a b : V}
    (path : Reach E a b) (different : a ≠ b) : ∃ v, E a v := by
  induction path with
  | refl => exact False.elim (different rfl)
  | @tail p q before edge ih =>
    classical
    by_cases same : a = p
    · exact ⟨q, same.symm ▸ edge⟩
    · exact ih same

theorem flat_marked_arbitrary_physical_return_remaining_strong_iff
    (vertices : FiniteListing V) {h r : V} (graph : FlatStrongGraph V h)
    (different : h ≠ r) (onlyEntry : ∀ b, graph.val r b → b = h) :
    Strong (inducedRelation graph.val (fun v => v ≠ r)) ↔
      ∀ a, OnlyOutputNeighbor (deleteVertex graph.val h) r a → graph.val a h := by
  let kept := fun v : V => v ≠ h ∧ v ≠ r
  let ordinary := subtypeListing vertices kept
  let entry : {v : V // v ≠ r} := ⟨h, different⟩
  have acyclic : Acyclic (inducedRelation graph.val kept) := by
    intro a b edge path
    exact graph.property.2.1 a.val b.val ⟨a.property.1, b.property.1, edge⟩
      (reach_map Subtype.val (fun a b edge => ⟨a.property.1, b.property.1, edge⟩) path)
  constructor
  · intro strong a only
    have ar : a ≠ r := by
      intro same
      have rh : r = h := onlyEntry r (same ▸ only.1.2.2)
      exact different rh.symm
    have notEntry : (⟨a, ar⟩ : {v : V // v ≠ r}) ≠ entry := by
      intro same
      exact only.1.1 (congrArg Subtype.val same)
    obtain ⟨b, edge⟩ := flatMarkedReturnFirstEdge (strong ⟨a, ar⟩ entry) notEntry
    classical
    by_cases atEntry : b.val = h
    · exact atEntry ▸ edge
    · exact False.elim (b.property (only.2 b.val ⟨only.1.1, atEntry, edge⟩))
  · intro saved
    have sinkReturns : ∀ a : {v // kept v}, Sink (inducedRelation graph.val kept) a → graph.val a.val h := by
      intro a sink
      classical
      by_cases returned : graph.val a.val h
      · exact returned
      · have only : ∀ b, deleteVertex graph.val h a.val b → b = r := by
          intro b edge
          by_cases atReturn : b = r
          · exact atReturn
          · exact False.elim (sink ⟨b, edge.2.1, atReturn⟩ edge.2.2)
        obtain ⟨b, edge⟩ := flatMarkedReturnFirstEdge (graph.property.1 a.val h) a.property.1
        have notEntry : b ≠ h := fun same => returned (same ▸ edge)
        have atReturn := only b ⟨a.property.1, notEntry, edge⟩
        have hit : deleteVertex graph.val h a.val r :=
          atReturn ▸ (⟨a.property.1, notEntry, edge⟩ : deleteVertex graph.val h a.val b)
        exact saved a.val ⟨hit, only⟩
    have enter : ∀ a : {v : V // v ≠ r}, Reach (inducedRelation graph.val (fun v => v ≠ r)) entry a := by
      intro a
      have path := flat_marked_entry_paths_avoid_return onlyEntry (graph.property.1 h a.val) a.property
      exact reach_subtype_lift (E := graph.val) (S := fun v => v ≠ r) different a.property path
    have exit : ∀ a : {v : V // v ≠ r}, Reach (inducedRelation graph.val (fun v => v ≠ r)) a entry := by
      intro a
      classical
      by_cases atEntry : a.val = h
      · have same : a = entry := Subtype.ext atEntry
        exact same.symm ▸ Reach.refl
      · let start : {v // kept v} := ⟨a.val, atEntry, a.property⟩
        obtain ⟨sink, terminal, path⟩ := dag_reaches_sink ordinary acyclic start
        let embed : {v // kept v} → {v : V // v ≠ r} := fun v => ⟨v.val, v.property.2⟩
        have prefixPath := reach_map (E := inducedRelation graph.val kept)
          (F := inducedRelation graph.val (fun v => v ≠ r)) embed (fun _ _ edge => edge) path
        change Reach (inducedRelation graph.val (fun v => v ≠ r)) a (embed sink) at prefixPath
        exact .tail prefixPath (sinkReturns sink terminal)
    exact fun a b => reach_trans (exit a) (enter b)

end ReducibleFlow.Formal

