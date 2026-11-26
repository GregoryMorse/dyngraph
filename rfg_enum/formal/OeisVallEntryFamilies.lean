module
public import OeisLabeledCfgFamilies
public import SesePolynomialIteration

@[expose] public section

/-! Literal A400123 graphs and A400559 triples, on their actual labels.
Reducibility is stated using unique headers on every simple directed cycle.
The exact fresh return has arcs e -> r and r -> g; g and e may coincide. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def OeisEverywhereCfgFamily (V : Type u) :=
  {relation : V → V → Prop // Loopless relation ∧ Strong relation ∧
    ∀ root, OeisUniqueCycleHeaders relation root}

def OeisSeseBlockFamily (V : Type u) :=
  {triple : (V → V → Prop) × (V × V) // Loopless triple.1 ∧ Strong triple.1 ∧
    ∀ root, OeisUniqueCycleHeaders (attachReturn triple.1 triple.2.2 triple.2.1) root}

def compileOeisEverywhereCfg (vertices : FiniteListing V)
    (graph : OeisEverywhereCfgFamily V) : RootSubsetGraph V (fun _ => True) :=
  ⟨graph.val, graph.property.2.1, graph.property.1, fun root _ =>
    (finite_collapse_iff_hu vertices.elements vertices.complete (graph.property.2.1 root)).mpr
      ((oeis_unique_cycle_headers_hu_iff (graph.property.2.1 root)).mp (graph.property.2.2 root))⟩

def extractOeisEverywhereCfg (graph : RootSubsetGraph V (fun _ => True)) :
    OeisEverywhereCfgFamily V :=
  ⟨graph.val, graph.property.2.1, graph.property.1, fun root =>
    (oeis_unique_cycle_headers_hu_iff (graph.property.1 root)).mpr
      (collapse_hu (graph.property.2.2 root True.intro))⟩

def compileOeisSeseBlock (vertices : FiniteListing V)
    (block : OeisSeseBlockFamily V) : SeseBlockStructure V :=
  ⟨block.val, block.property.1, block.property.2.1, fun root =>
    (finite_collapse_iff_hu (optionVertexListing vertices).elements (optionVertexListing vertices).complete
      (attach_return_strong block.property.2.1 root)).mpr
        ((oeis_unique_cycle_headers_hu_iff (attach_return_strong block.property.2.1 root)).mp
          (block.property.2.2 root))⟩

def extractOeisSeseBlock (block : SeseBlockStructure V) : OeisSeseBlockFamily V :=
  ⟨block.val, block.property.1, block.property.2.1, fun root =>
    (oeis_unique_cycle_headers_hu_iff (attach_return_strong block.property.2.1 root)).mpr
      (collapse_hu (block.property.2.2 root))⟩

theorem oeis_everywhere_cfg_compile_extract (vertices : FiniteListing V)
    (graph : RootSubsetGraph V (fun _ => True)) :
    compileOeisEverywhereCfg vertices (extractOeisEverywhereCfg graph) = graph := Subtype.ext rfl

theorem oeis_everywhere_cfg_extract_compile (vertices : FiniteListing V)
    (graph : OeisEverywhereCfgFamily V) :
    extractOeisEverywhereCfg (compileOeisEverywhereCfg vertices graph) = graph := Subtype.ext rfl

theorem oeis_sese_block_compile_extract (vertices : FiniteListing V)
    (block : SeseBlockStructure V) :
    compileOeisSeseBlock vertices (extractOeisSeseBlock block) = block := Subtype.ext rfl

theorem oeis_sese_block_extract_compile (vertices : FiniteListing V)
    (block : OeisSeseBlockFamily V) :
    extractOeisSeseBlock (compileOeisSeseBlock vertices block) = block := Subtype.ext rfl

theorem oeis_sese_block_literal_return (block : OeisSeseBlockFamily V) (a b : V) :
    attachReturn block.val.1 block.val.2.2 block.val.2.1 (some a) (some b) ↔ block.val.1 a b := Iff.rfl

theorem oeis_sese_block_literal_exit (block : OeisSeseBlockFamily V) (a : V) :
    attachReturn block.val.1 block.val.2.2 block.val.2.1 (some a) none ↔ a = block.val.2.2 := Iff.rfl

theorem oeis_sese_block_literal_entry (block : OeisSeseBlockFamily V) (b : V) :
    attachReturn block.val.1 block.val.2.2 block.val.2.1 none (some b) ↔ b = block.val.2.1 := Iff.rfl

noncomputable def oeisEverywhereCfgListing (vertices : FiniteListing V) :
    FiniteListing (OeisEverywhereCfgFamily V) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def oeisSeseBlockListing (vertices : FiniteListing V) :
    FiniteListing (OeisSeseBlockFamily V) :=
  subtypeListing (productListing (relationListing vertices.elements vertices.complete)
    (productListing vertices vertices)) _

theorem oeis_everywhere_cfg_original_count (vertices : FiniteListing V) :
    finiteCardinality ⟨oeisEverywhereCfgListing vertices⟩ = RootSubsetNumber vertices (fun _ => True) :=
  cardinality_bijection _ _ (compileOeisEverywhereCfg vertices) extractOeisEverywhereCfg
    (oeis_everywhere_cfg_extract_compile vertices) (oeis_everywhere_cfg_compile_extract vertices)

theorem oeis_sese_block_original_count (vertices : FiniteListing V) :
    finiteCardinality ⟨oeisSeseBlockListing vertices⟩ =
      finiteCardinality ⟨seseBlockStructureListing vertices⟩ :=
  cardinality_bijection _ _ (compileOeisSeseBlock vertices) extractOeisSeseBlock
    (oeis_sese_block_extract_compile vertices) (oeis_sese_block_compile_extract vertices)

noncomputable def A400123EntryNumber (n : Nat) : Nat :=
  finiteCardinality ⟨oeisEverywhereCfgListing (finListing n)⟩

noncomputable def A400559EntryNumber (n : Nat) : Nat :=
  finiteCardinality ⟨oeisSeseBlockListing (finListing n)⟩

theorem a400123_literal_count (n : Nat) : A400123EntryNumber n = EverywhereStrongNumber n :=
  oeis_everywhere_cfg_original_count (finListing n)

theorem a400559_literal_count (n : Nat) : A400559EntryNumber n = SeseBlockNumber n :=
  oeis_sese_block_original_count (finListing n)

end ReducibleFlow.Formal

