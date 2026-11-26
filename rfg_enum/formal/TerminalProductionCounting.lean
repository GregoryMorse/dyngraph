module
public import TerminalProductionBijection
public import PrueferWordSums

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {B : Type u} {C : Type w}

theorem terminal_port_outer_count (outerVertices : FiniteListing C) (a : C) :
    finiteCardinality ⟨flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none⟩ =
      Factorial (outerVertices.elements.length - 1) := by
  have count := flat_terminal_graph_factorial (optionVertexListing outerVertices)
    (show (none : Option C) ≠ some a by simp)
  rw [option_vertex_listing_length] at count
  have index : 1 + outerVertices.elements.length - 2 = outerVertices.elements.length - 1 := by omega
  exact count.trans (congrArg Factorial index)

theorem terminal_port_exit_outer_count (innerVertices : FiniteListing B)
    (outerVertices : FiniteListing C) (a : C) {entry b : B}
    (inner : TwoRootTerminalGraph B entry b) :
    finiteCardinality ⟨productListing (allowedTerminalExitListing innerVertices inner.val entry)
      (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none)⟩ =
      2 * Factorial (outerVertices.elements.length - 1) := by
  rw [cardinality_product ⟨allowedTerminalExitListing innerVertices inner.val entry⟩
    ⟨flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none⟩,
    allowed_terminal_exit_count innerVertices inner.property, terminal_port_outer_count]

theorem terminal_port_entry_count (innerVertices : FiniteListing B)
    (outerVertices : FiniteListing C) (a : C) (entry b : B) :
    finiteCardinality ⟨sigmaListing (twoRootTerminalGraphListing innerVertices entry b)
      (fun inner => productListing (allowedTerminalExitListing innerVertices inner.val entry)
        (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none))⟩ =
      finiteCardinality ⟨twoRootTerminalGraphListing innerVertices entry b⟩ *
        (2 * Factorial (outerVertices.elements.length - 1)) := by
  rw [cardinality_sigma (twoRootTerminalGraphListing innerVertices entry b)
    (fun inner => ⟨productListing (allowedTerminalExitListing innerVertices inner.val entry)
      (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none)⟩)]
  have rows : (fun inner : TwoRootTerminalGraph B entry b =>
      finiteCardinality ⟨productListing (allowedTerminalExitListing innerVertices inner.val entry)
        (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none)⟩) =
      (fun _ => 2 * Factorial (outerVertices.elements.length - 1)) :=
    funext (terminal_port_exit_outer_count innerVertices outerVertices a)
  rw [rows, sum_map_constant, cardinality_from_listing _ (twoRootTerminalGraphListing innerVertices entry b)]

/-- The fixed-block contribution counts every inner graph, its two
exit choices, and every flat outer order independently and exactly once. -/
theorem terminal_fixed_block_count (innerVertices : FiniteListing B)
    (outerVertices : FiniteListing C) (a : C) (b : B) :
    finiteCardinality ⟨fixedBlockTerminalGraphListing innerVertices outerVertices a b⟩ =
      (innerVertices.elements.map (fun entry =>
        finiteCardinality ⟨twoRootTerminalGraphListing innerVertices entry b⟩)).sum *
        (2 * Factorial (outerVertices.elements.length - 1)) := by
  rw [terminal_fixed_block_production_count innerVertices outerVertices a b]
  change finiteCardinality ⟨sigmaListing innerVertices (fun entry =>
    sigmaListing (twoRootTerminalGraphListing innerVertices entry b) (fun inner =>
      productListing (allowedTerminalExitListing innerVertices inner.val entry)
        (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none)))⟩ = _
  rw [cardinality_sigma innerVertices (fun entry => ⟨sigmaListing
    (twoRootTerminalGraphListing innerVertices entry b)
    (fun inner => productListing (allowedTerminalExitListing innerVertices inner.val entry)
      (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none))⟩)]
  have rows : (fun entry => finiteCardinality ⟨sigmaListing
      (twoRootTerminalGraphListing innerVertices entry b)
      (fun inner => productListing (allowedTerminalExitListing innerVertices inner.val entry)
        (flatTerminalGraphListing (optionVertexListing outerVertices) (some a) none))⟩) =
      (fun entry => finiteCardinality ⟨twoRootTerminalGraphListing innerVertices entry b⟩ *
        (2 * Factorial (outerVertices.elements.length - 1))) :=
    funext (fun entry => terminal_port_entry_count innerVertices outerVertices a entry b)
  rw [rows, sum_map_mul_right_nat]

end ReducibleFlow.Formal

