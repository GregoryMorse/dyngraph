module
public import TerminalExitChoices
public import SigmaCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {B : Type u} {C : Type w}

abbrev TwoRootTerminalGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // TwoRootTerminal E a b}

noncomputable def twoRootTerminalGraphListing (vertices : FiniteListing B) (a b : B) :
    FiniteListing (TwoRootTerminalGraph B a b) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

/-- Entry, inner graph, and two independent choices: the allowed exit
and the flat outer graph. All graphs retain their original labels. -/
abbrev TerminalPortProduction (B : Type u) (C : Type w) (a : C) (b : B) :=
  Σ entry : B, Σ inner : TwoRootTerminalGraph B entry b,
    AllowedTerminalExit inner.val entry × FlatTerminalGraph (Option C) (some a) none

noncomputable def terminalPortProductionListing (innerVertices : FiniteListing B)
    (outerVertices : FiniteListing C) (a : C) (b : B) :
    FiniteListing (TerminalPortProduction B C a b) :=
  sigmaListing innerVertices (fun entry =>
    sigmaListing (twoRootTerminalGraphListing innerVertices entry b) (fun inner =>
      productListing (allowedTerminalExitListing innerVertices inner.val entry)
        (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none)))

noncomputable def fixedBlockTerminalGraphListing (innerVertices : FiniteListing B)
    (outerVertices : FiniteListing C) (a : C) (b : B) :
    FiniteListing (FixedBlockTerminalGraph B C a b) :=
  let vertices := sumListing innerVertices outerVertices
  subtypeListing (relationListing vertices.elements vertices.complete) _

def terminalPortProductionGraph (innerVertices : FiniteListing B) (outerVertices : FiniteListing C)
    (a : C) (b : B) (data : TerminalPortProduction B C a b) : FixedBlockTerminalGraph B C a b :=
  ⟨terminalPortRelation data.snd.fst.val data.snd.snd.2.val data.fst data.snd.snd.1.val,
    terminal_port_terminal innerVertices outerVertices data.snd.fst.property data.snd.snd.2.property.1
      data.snd.snd.1.property,
    terminal_port_nonflat data.snd.fst.property,
    terminal_port_canonical_block data.snd.fst.property.strong data.snd.snd.2.property.2 b⟩

theorem terminal_port_production_graph_injective (innerVertices : FiniteListing B)
    (outerVertices : FiniteListing C) (a : C) (b : B)
    (first second : TerminalPortProduction B C a b)
    (same : terminalPortProductionGraph innerVertices outerVertices a b first =
      terminalPortProductionGraph innerVertices outerVertices a b second) : first = second := by
  rcases first with ⟨entry, inner, exit, outer⟩
  rcases second with ⟨otherEntry, otherInner, otherExit, otherOuter⟩
  have edges := congrArg Subtype.val same
  obtain ⟨innerEq, outerEq, entryEq, exitEq⟩ := terminal_port_production_injective
    outer.property.1.loopless otherOuter.property.1.loopless outer.property.1.strong a edges
  cases entryEq
  have innerSame : inner = otherInner := Subtype.ext innerEq
  cases innerSame
  have exitSame : exit = otherExit := Subtype.ext exitEq
  have outerSame : outer = otherOuter := Subtype.ext outerEq
  cases exitSame
  cases outerSame
  rfl

theorem terminal_port_production_graph_surjective (innerVertices : FiniteListing B)
    (outerVertices : FiniteListing C) (a : C) (b : B) (graph : FixedBlockTerminalGraph B C a b) :
    ∃ data, terminalPortProductionGraph innerVertices outerVertices a b data = graph := by
  obtain ⟨entry, exit, inner, outer, flat, allowed, reconstruct⟩ :=
    terminal_port_complete_data innerVertices outerVertices a b graph
  exact ⟨⟨entry, ⟨terminalPortInner graph.val, inner⟩,
    ⟨exit, allowed⟩, ⟨terminalPortOuter graph.val, outer, flat⟩⟩, Subtype.ext reconstruct⟩

noncomputable def terminalPortProductionDecode (innerVertices : FiniteListing B)
    (outerVertices : FiniteListing C) (a : C) (b : B) (graph : FixedBlockTerminalGraph B C a b) :
    TerminalPortProduction B C a b :=
  Classical.choose (terminal_port_production_graph_surjective innerVertices outerVertices a b graph)

theorem terminal_port_production_graph_roundtrip (innerVertices : FiniteListing B)
    (outerVertices : FiniteListing C) (a : C) (b : B) (graph : FixedBlockTerminalGraph B C a b) :
    terminalPortProductionGraph innerVertices outerVertices a b
      (terminalPortProductionDecode innerVertices outerVertices a b graph) = graph :=
  Classical.choose_spec (terminal_port_production_graph_surjective innerVertices outerVertices a b graph)

theorem terminal_port_production_data_roundtrip (innerVertices : FiniteListing B)
    (outerVertices : FiniteListing C) (a : C) (b : B) (data : TerminalPortProduction B C a b) :
    terminalPortProductionDecode innerVertices outerVertices a b
      (terminalPortProductionGraph innerVertices outerVertices a b data) = data :=
  terminal_port_production_graph_injective innerVertices outerVertices a b _ _
    (terminal_port_production_graph_roundtrip innerVertices outerVertices a b _)

/-- The count equality is induced by an explicit production map and
its proved inverse, not by a recurrence supplied as an assumption. -/
theorem terminal_fixed_block_production_count (innerVertices : FiniteListing B)
    (outerVertices : FiniteListing C) (a : C) (b : B) :
    finiteCardinality ⟨fixedBlockTerminalGraphListing innerVertices outerVertices a b⟩ =
      finiteCardinality ⟨terminalPortProductionListing innerVertices outerVertices a b⟩ :=
  cardinality_bijection _ _ (terminalPortProductionDecode innerVertices outerVertices a b)
    (terminalPortProductionGraph innerVertices outerVertices a b)
    (terminal_port_production_graph_roundtrip innerVertices outerVertices a b)
    (terminal_port_production_data_roundtrip innerVertices outerVertices a b)

end ReducibleFlow.Formal

