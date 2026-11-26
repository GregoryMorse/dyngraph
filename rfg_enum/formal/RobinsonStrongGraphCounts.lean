module
public import GeneralEntryExitSizeFormula
public import MomentEndpoints

@[expose] public section

/-! Identify the actual coincident entry/exit family with the manuscript's
literal loopless strong graphs, retaining every relation and label. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def robinsonStrongFromEntryExit {h : V} (graph : GeneralEntryExitCfg V h h) : StrongSimpleGraph V :=
  ⟨graph.val, fun a b => reach_trans (graph.property.2.2 a) (graph.property.2.1 b), graph.property.1⟩

def robinsonEntryExitFromStrong (h : V) (graph : StrongSimpleGraph V) : GeneralEntryExitCfg V h h :=
  ⟨graph.val, graph.property.2, graph.property.1 h, fun v => graph.property.1 v h⟩

theorem robinson_strong_entry_exit_roundtrip {h : V} (graph : GeneralEntryExitCfg V h h) :
    robinsonEntryExitFromStrong h (robinsonStrongFromEntryExit graph) = graph := Subtype.ext rfl

theorem robinson_entry_exit_strong_roundtrip (h : V) (graph : StrongSimpleGraph V) :
    robinsonStrongFromEntryExit (robinsonEntryExitFromStrong h graph) = graph := Subtype.ext rfl

theorem robinson_entry_exit_coincident_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨generalEntryExitCfgListing vertices h h⟩ =
      finiteCardinality ⟨strongSimpleGraphListing vertices⟩ :=
  cardinality_bijection _ _ robinsonStrongFromEntryExit (robinsonEntryExitFromStrong h)
    robinson_strong_entry_exit_roundtrip (robinson_entry_exit_strong_roundtrip h)

def robinsonStrongGraphTransport (labels : LabelIso V W) (graph : StrongSimpleGraph V) : StrongSimpleGraph W :=
  ⟨transportedRelation labels graph.val, graph_iso_strong (transportedRelationIso labels graph.val) graph.property.1,
    fun v => graph.property.2 (labels.backward v)⟩

theorem robinson_strong_graph_count_relabel (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W) :
    finiteCardinality ⟨strongSimpleGraphListing source⟩ = finiteCardinality ⟨strongSimpleGraphListing target⟩ :=
  cardinality_bijection _ _ (robinsonStrongGraphTransport labels) (robinsonStrongGraphTransport labels.symm)
    (fun graph => Subtype.ext (transported_relation_roundtrip labels graph.val))
    (fun graph => Subtype.ext (transported_relation_roundtrip labels.symm graph.val))

theorem robinson_strong_graph_count_by_size (vertices : FiniteListing V) :
    finiteCardinality ⟨strongSimpleGraphListing vertices⟩ = StrongSimpleNumber vertices.elements.length :=
  robinson_strong_graph_count_relabel vertices (finListing vertices.elements.length) (listingLabelIso vertices)

theorem robinson_strong_empty : StrongSimpleNumber 0 = 1 := by
  let forward : StrongSimpleGraph (Fin 0) → GeneralLooplessGraph (Fin 0) :=
    fun graph => ⟨graph.val, graph.property.2⟩
  let backward : GeneralLooplessGraph (Fin 0) → StrongSimpleGraph (Fin 0) :=
    fun graph => ⟨graph.val, fun v _ => Fin.elim0 v, graph.property⟩
  have counted := cardinality_bijection ⟨strongSimpleGraphListing (finListing 0)⟩
    ⟨generalLooplessGraphListing (finListing 0)⟩ forward backward
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)
  rw [general_loopless_graph_cardinality (finListing 0), fin_listing_length] at counted
  exact counted

theorem robinson_strong_singleton : StrongSimpleNumber 1 = 1 := by
  have counted := robinson_entry_exit_coincident_count (finListing 1) (⟨0, by omega⟩ : Fin 1)
  change GeneralEntryExitCfgNumber 1 = StrongSimpleNumber 1 at counted
  rw [general_entry_exit_cfg_singleton] at counted
  exact counted.symm

end ReducibleFlow.Formal

