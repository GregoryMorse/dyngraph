module
public import MarkedSourceSelectedProducts
public import StrongSetAllPeriods

@[expose] public section

/-! A fixed physical root turns the entire one-SCC-orbit graph family
into the WHOLE Strong fixed-graph family. BOTH graph/atom inverse maps
and actual root-SCC support are proved; no period/count model assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem fixed_root_single_block_graph_strong (permutation : LabelIso V V) (root : V)
    (fixed : permutation.forward root = root) {loops : Bool}
    (graph : StrongSetSingleOrbitGraph permutation root loops) : Strong graph.val.val.val := by
  have fixedBlock : (equivariantPartitionBlockPermutation (strongSetFixedExtract graph.val).fst).forward
      (componentOf graph.val.val.val root) = componentOf graph.val.val.val root := by
    change componentOf graph.val.val.val (permutation.forward root) = componentOf graph.val.val.val root
    rw [fixed]
  have allRoot : ∀ vertex, SameSCC graph.val.val.val root vertex := by
    intro vertex
    have orbit := permutation_orbit_eq_iff.mpr (same_permutation_orbit_symm
      (graph.property (componentOf graph.val.val.val vertex)))
    exact component_eq_iff.mp ((fixed_permutation_orbit_singleton _ _ _ fixedBlock).mp orbit).symm
  intro first last
  exact reach_trans (allRoot first).2 (allRoot last).1

def fixedRootSingleOrbitToStrong (permutation : LabelIso V V) (root : V) (fixed : permutation.forward root = root)
    {loops : Bool} (graph : StrongSetSingleOrbitGraph permutation root loops) : StrongSetInvariantAtom permutation loops :=
  ⟨⟨graph.val.val.val, fixed_root_single_block_graph_strong permutation root fixed graph, graph.val.val.property.1⟩,
    graph.val.property⟩

def strongToFixedRootSingleOrbit (permutation : LabelIso V V) (root : V) {loops : Bool}
    (graph : StrongSetInvariantAtom permutation loops) : StrongSetSingleOrbitGraph permutation root loops := by
  let discrete : StrongSetFixedGraph permutation loops :=
    ⟨⟨graph.val.val, graph.val.property.2, fun a b _ => ⟨graph.val.property.1 a b, graph.val.property.1 b a⟩⟩, graph.property⟩
  refine ⟨discrete, ?_⟩
  intro component
  induction component using Quotient.inductionOn with
  | h vertex =>
    have same : componentOf graph.val.val root = componentOf graph.val.val vertex :=
      component_eq_iff.mpr ⟨graph.val.property.1 root vertex, graph.val.property.1 vertex root⟩
    change SamePermutationOrbit (equivariantPartitionBlockPermutation (strongSetFixedExtract discrete).fst)
      (componentOf graph.val.val root) (componentOf graph.val.val vertex)
    rw [← same]
    exact Reach.refl

theorem fixed_root_single_strong_graph_roundtrip (permutation : LabelIso V V) (root : V)
    (fixed : permutation.forward root = root) {loops : Bool} (graph : StrongSetSingleOrbitGraph permutation root loops) :
    strongToFixedRootSingleOrbit permutation root (fixedRootSingleOrbitToStrong permutation root fixed graph) = graph := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  rfl

theorem fixed_root_strong_single_atom_roundtrip (permutation : LabelIso V V) (root : V)
    (fixed : permutation.forward root = root) {loops : Bool} (graph : StrongSetInvariantAtom permutation loops) :
    fixedRootSingleOrbitToStrong permutation root fixed (strongToFixedRootSingleOrbit permutation root graph) = graph :=
  Subtype.ext (Subtype.ext rfl)

def fixedRootSingleStrongLabels (permutation : LabelIso V V) (root : V) (fixed : permutation.forward root = root)
    (loops : Bool) : LabelIso (StrongSetSingleOrbitGraph permutation root loops) (StrongSetInvariantAtom permutation loops) where
  forward := fixedRootSingleOrbitToStrong permutation root fixed
  backward := strongToFixedRootSingleOrbit permutation root
  left_inverse := fixed_root_single_strong_graph_roundtrip permutation root fixed
  right_inverse := fixed_root_strong_single_atom_roundtrip permutation root fixed

theorem fixed_root_single_orbit_whole_strong_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) (fixed : permutation.forward root = root) (loops : Bool) :
    strongSetSingleOrbitCount vertices permutation root loops = finiteCardinality ⟨strongSetInvariantAtomListing vertices permutation loops⟩ := by
  rw [← strong_set_single_orbit_whole_literal_graph_count]
  exact cardinality_bijection _ _ (fixedRootSingleStrongLabels permutation root fixed loops).forward
    (fixedRootSingleStrongLabels permutation root fixed loops).backward
    (fixedRootSingleStrongLabels permutation root fixed loops).left_inverse
    (fixedRootSingleStrongLabels permutation root fixed loops).right_inverse

theorem fixed_root_anchor_extracted_actual_SCC (permutation : LabelIso V V) (root : V)
    (fixed : permutation.forward root = root) (loops : Bool) (graph : StrongSetFixedGraph permutation loops) (vertex : V) :
    ((strongSetAnchorGraphLabels permutation root loops).forward graph).fst.fst.val.val vertex ↔
      SameSCC graph.val.val root vertex := by
  rw [strong_set_anchor_extracted_support]
  change SamePermutationOrbit (equivariantPartitionBlockPermutation (strongSetFixedExtract graph).fst)
    (componentOf graph.val.val root) (componentOf graph.val.val vertex) ↔ SameSCC graph.val.val root vertex
  have fixedBlock : (equivariantPartitionBlockPermutation (strongSetFixedExtract graph).fst).forward
      (componentOf graph.val.val root) = componentOf graph.val.val root := by
    change componentOf graph.val.val (permutation.forward root) = componentOf graph.val.val root
    rw [fixed]
  constructor
  · intro same
    exact component_eq_iff.mp ((fixed_permutation_orbit_singleton _ _ _ fixedBlock).mp
      (permutation_orbit_eq_iff.mpr (same_permutation_orbit_symm same))).symm
  · intro same
    rw [← component_eq_iff] at same
    rw [same]
    exact Reach.refl

end ReducibleFlow.Formal

