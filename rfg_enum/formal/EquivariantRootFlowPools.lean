module
public import RootFlowHeaderPools
public import EquivariantPoolReachability
public import EquivariantSourcePoolComponents

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe p u c
variable {P : Type p} {V : Type u} {C : Type c}

def RootFlowHeaderPermutationInvariant (owner : V → C) (poolPermutation : LabelIso P P)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso C C)
    (graph : RootFlowHeaderGraph P owner) : Prop :=
  ∀ tail head, graph.val.val tail head ↔
    graph.val.val ((poolPermutation.sum tailPermutation).forward tail)
      ((sourceRootPoolPermutation.sum headPermutation).forward head)

abbrev EquivariantRootFlowHeaderGraph (owner : V → C) (poolPermutation : LabelIso P P)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso C C) :=
  {graph : RootFlowHeaderGraph P owner //
    RootFlowHeaderPermutationInvariant owner poolPermutation tailPermutation headPermutation graph}

noncomputable def equivariantRootFlowHeaderGraphListing (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing C) (owner : V → C)
    (poolPermutation : LabelIso P P) (tailPermutation : LabelIso V V) (headPermutation : LabelIso C C) :
    FiniteListing (EquivariantRootFlowHeaderGraph owner poolPermutation tailPermutation headPermutation) :=
  subtypeListing (rootFlowHeaderGraphListing pools tails heads owner) _

theorem root_flow_pool_invariant_iff (owner : V → C) (poolPermutation : LabelIso P P)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso C C) (graph : RootFlowHeaderGraph P owner) :
    RootFlowHeaderPermutationInvariant owner poolPermutation tailPermutation headPermutation graph ↔
      PoolHeaderPermutationInvariant owner tailPermutation headPermutation poolPermutation
        (rootFlowToPoolHeaderGraph owner graph) := by
  constructor
  · intro invariant
    exact ⟨fun tail head => invariant (.inr tail) (.inr head),
      fun pool head => invariant (.inl pool) (.inr head)⟩
  · intro invariant tail head
    have reconstructed := root_flow_pool_relation_reconstructed owner graph
    change graph.val.val tail head ↔ graph.val.val _ _
    rw [← reconstructed]
    cases tail with
    | inl pool =>
      cases head with
      | inl tag => exact Iff.rfl
      | inr head => exact invariant.2 pool head
    | inr tail =>
      cases head with
      | inl tag => exact Iff.rfl
      | inr head => exact invariant.1 tail head

theorem reachable_pool_root_flow_invariant (owner : V → C) (poolPermutation : LabelIso P P)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso C C)
    (graph : EquivariantReachablePoolHeaderGraph owner tailPermutation headPermutation poolPermutation) :
    RootFlowHeaderPermutationInvariant owner poolPermutation tailPermutation headPermutation
      (reachablePoolToRootFlow owner ⟨graph.val.val, graph.property⟩) := by
  intro tail head
  cases tail with
  | inl pool =>
    cases head with
    | inl tag => exact Iff.rfl
    | inr head => exact graph.val.property.2 pool head
  | inr tail =>
    cases head with
    | inl tag => exact Iff.rfl
    | inr head => exact graph.val.property.1 tail head

noncomputable def equivariantRootFlowPoolLabels (owner : V → C) (poolPermutation : LabelIso P P)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso C C) :
    LabelIso (EquivariantRootFlowHeaderGraph owner poolPermutation tailPermutation headPermutation)
      (EquivariantReachablePoolHeaderGraph owner tailPermutation headPermutation poolPermutation) where
  forward graph :=
    ⟨⟨rootFlowToPoolHeaderGraph owner graph.val,
      (root_flow_pool_invariant_iff owner poolPermutation tailPermutation headPermutation graph.val).mp graph.property⟩,
      root_flow_pool_reached owner graph.val⟩
  backward graph :=
    ⟨reachablePoolToRootFlow owner ⟨graph.val.val, graph.property⟩,
      reachable_pool_root_flow_invariant owner poolPermutation tailPermutation headPermutation graph⟩
  left_inverse graph := Subtype.ext (root_flow_reachable_pool_root_flow owner graph.val)
  right_inverse graph := by
    apply Subtype.ext
    apply Subtype.ext
    change rootFlowToPoolHeaderGraph owner (reachablePoolToRootFlow owner ⟨graph.val.val, graph.property⟩) = graph.val.val
    exact congrArg (fun data : ReachablePoolHeaderGraph P owner => data.val)
      (reachable_pool_root_flow_reachable_pool owner ⟨graph.val.val, graph.property⟩)

theorem equivariant_root_flow_pool_count (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) (poolPermutation : LabelIso P P)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso C C) :
    finiteCardinality ⟨equivariantRootFlowHeaderGraphListing pools tails heads owner
      poolPermutation tailPermutation headPermutation⟩ =
      finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner
        tailPermutation headPermutation poolPermutation⟩ := by
  let labels := equivariantRootFlowPoolLabels owner poolPermutation tailPermutation headPermutation
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal

