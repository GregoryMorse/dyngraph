module
public import LabeledTableCachedEvaluation
public import DominatorTree

@[expose] public section

/-! Literal published labeled CFG/source/strong families. Cycle headers
are defined on actual simple directed cycles, with uniqueness proved from
root reachability. Each complete family is identified with the original
T1/T2 count family; its underlying graph and labels are unchanged. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def OeisUniqueCycleHeaders (relation : V → V → Prop) (h : V) : Prop :=
  ∀ start vertices, SimpleCycle relation start vertices →
    ∃ header, (header ∈ vertices ∧ ∀ v, v ∈ vertices → Dominates relation h header v) ∧
      ∀ other, other ∈ vertices →
        (∀ v, v ∈ vertices → Dominates relation h other v) → other = header

theorem oeis_unique_cycle_headers_hu_iff {relation : V → V → Prop} {h : V}
    (flow : Flow relation h) : OeisUniqueCycleHeaders relation h ↔ HUreducible relation h := by
  constructor
  · intro unique
    apply cycle_headers_hu
    intro start vertices cycle
    obtain ⟨header, property, _⟩ := unique start vertices cycle
    exact ⟨header, property⟩
  · intro hu start vertices cycle
    obtain ⟨header, member, dominates⟩ := hu_has_cycle_headers hu start vertices cycle
    refine ⟨header, ⟨member, dominates⟩, ?_⟩
    intro other otherMember otherDominates
    exact dominates_antisymm (flow header) (otherDominates header member) (dominates other otherMember)

def OeisRootedCfgFamily (V : Type u) (h : V) :=
  {relation : V → V → Prop // Loopless relation ∧ Flow relation h ∧ OeisUniqueCycleHeaders relation h}

def OeisSourceCfgFamily (V : Type u) (h : V) :=
  {relation : V → V → Prop // Loopless relation ∧ Flow relation h ∧
    Source relation h ∧ OeisUniqueCycleHeaders relation h}

def OeisStrongCfgFamily (V : Type u) (h : V) :=
  {relation : V → V → Prop // Loopless relation ∧ Strong relation ∧ OeisUniqueCycleHeaders relation h}

def compileOeisRootedCfg (vertices : FiniteListing V) {h : V}
    (graph : OeisRootedCfgFamily V h) : SimpleCoreFamily (RootedReducible h) :=
  ⟨graph.val, graph.property.1, graph.property.2.1,
    (finite_collapse_iff_hu vertices.elements vertices.complete graph.property.2.1).mpr
      ((oeis_unique_cycle_headers_hu_iff graph.property.2.1).mp graph.property.2.2)⟩

def extractOeisRootedCfg {h : V} (graph : SimpleCoreFamily (RootedReducible h)) : OeisRootedCfgFamily V h :=
  ⟨graph.val, graph.property.1, graph.property.2.1,
    (oeis_unique_cycle_headers_hu_iff graph.property.2.1).mpr (collapse_hu graph.property.2.2)⟩

def compileOeisSourceCfg (vertices : FiniteListing V) {h : V}
    (graph : OeisSourceCfgFamily V h) : SimpleCoreFamily (RootedSource h) :=
  ⟨graph.val, graph.property.1, ⟨graph.property.2.1,
    (finite_collapse_iff_hu vertices.elements vertices.complete graph.property.2.1).mpr
      ((oeis_unique_cycle_headers_hu_iff graph.property.2.1).mp graph.property.2.2.2)⟩,
    graph.property.2.2.1⟩

def extractOeisSourceCfg {h : V} (graph : SimpleCoreFamily (RootedSource h)) : OeisSourceCfgFamily V h :=
  ⟨graph.val, graph.property.1, graph.property.2.1.1, graph.property.2.2,
    (oeis_unique_cycle_headers_hu_iff graph.property.2.1.1).mpr (collapse_hu graph.property.2.1.2)⟩

def compileOeisStrongCfg (vertices : FiniteListing V) {h : V}
    (graph : OeisStrongCfgFamily V h) : StrongRootedGraph V h :=
  ⟨graph.val, graph.property.2.1, graph.property.1,
    (finite_collapse_iff_hu vertices.elements vertices.complete (graph.property.2.1 h)).mpr
      ((oeis_unique_cycle_headers_hu_iff (graph.property.2.1 h)).mp graph.property.2.2)⟩

def extractOeisStrongCfg {h : V} (graph : StrongRootedGraph V h) : OeisStrongCfgFamily V h :=
  ⟨graph.val, graph.property.2.1, graph.property.1,
    (oeis_unique_cycle_headers_hu_iff (graph.property.1 h)).mpr (collapse_hu graph.property.2.2)⟩

theorem oeis_rooted_cfg_compile_extract (vertices : FiniteListing V) {h : V}
    (graph : SimpleCoreFamily (RootedReducible h)) :
    compileOeisRootedCfg vertices (extractOeisRootedCfg graph) = graph := Subtype.ext rfl

theorem oeis_rooted_cfg_extract_compile (vertices : FiniteListing V) {h : V}
    (graph : OeisRootedCfgFamily V h) :
    extractOeisRootedCfg (compileOeisRootedCfg vertices graph) = graph := Subtype.ext rfl

theorem oeis_source_cfg_compile_extract (vertices : FiniteListing V) {h : V}
    (graph : SimpleCoreFamily (RootedSource h)) :
    compileOeisSourceCfg vertices (extractOeisSourceCfg graph) = graph := Subtype.ext rfl

theorem oeis_source_cfg_extract_compile (vertices : FiniteListing V) {h : V}
    (graph : OeisSourceCfgFamily V h) :
    extractOeisSourceCfg (compileOeisSourceCfg vertices graph) = graph := Subtype.ext rfl

theorem oeis_strong_cfg_compile_extract (vertices : FiniteListing V) {h : V}
    (graph : StrongRootedGraph V h) :
    compileOeisStrongCfg vertices (extractOeisStrongCfg graph) = graph := Subtype.ext rfl

theorem oeis_strong_cfg_extract_compile (vertices : FiniteListing V) {h : V}
    (graph : OeisStrongCfgFamily V h) :
    extractOeisStrongCfg (compileOeisStrongCfg vertices graph) = graph := Subtype.ext rfl

noncomputable def oeisRootedCfgListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (OeisRootedCfgFamily V h) := subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def oeisSourceCfgListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (OeisSourceCfgFamily V h) := subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def oeisStrongCfgListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (OeisStrongCfgFamily V h) := subtypeListing (relationListing vertices.elements vertices.complete) _

theorem oeis_rooted_cfg_original_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨oeisRootedCfgListing vertices h⟩ = simpleLabeledCount vertices (RootedReducible h) :=
  cardinality_bijection _ _ (compileOeisRootedCfg vertices) extractOeisRootedCfg
    (oeis_rooted_cfg_extract_compile vertices) (oeis_rooted_cfg_compile_extract vertices)

theorem oeis_source_cfg_original_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨oeisSourceCfgListing vertices h⟩ = simpleLabeledCount vertices (RootedSource h) :=
  cardinality_bijection _ _ (compileOeisSourceCfg vertices) extractOeisSourceCfg
    (oeis_source_cfg_extract_compile vertices) (oeis_source_cfg_compile_extract vertices)

theorem oeis_strong_cfg_original_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨oeisStrongCfgListing vertices h⟩ =
      finiteCardinality ⟨strongRootedGraphListing vertices h⟩ :=
  cardinality_bijection _ _ (compileOeisStrongCfg vertices) extractOeisStrongCfg
    (oeis_strong_cfg_extract_compile vertices) (oeis_strong_cfg_compile_extract vertices)

end ReducibleFlow.Formal

