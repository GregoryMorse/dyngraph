module
public import EquivariantAcyclicInventoryConfigurations
public import ReachableHeaderLayerCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p c d
variable {V : Type u} {I : Type w} {P : Type p} {C : Type c} {D : Type d}

theorem pool_reached_permutation_invariant (poolPermutation : LabelIso P P) (headPermutation : LabelIso I I)
    (edges : I → I → Prop) (feeds : P → I → Prop) (edgeInvariant : PermutationInvariant headPermutation edges)
    (feedInvariant : ∀ pool head, feeds pool head ↔ feeds (poolPermutation.forward pool) (headPermutation.forward head))
    (head : I) : PoolReached edges feeds head ↔ PoolReached edges feeds (headPermutation.forward head) := by
  constructor
  · intro ⟨pool, start, feed, path⟩
    exact ⟨poolPermutation.forward pool, headPermutation.forward start, (feedInvariant pool start).mp feed,
      reach_map headPermutation.forward (fun a b edge => (edgeInvariant a b).mp edge) path⟩
  · intro ⟨pool, start, feed, path⟩
    have oldFeed : feeds (poolPermutation.backward pool) (headPermutation.backward start) :=
      (feedInvariant (poolPermutation.backward pool) (headPermutation.backward start)).mpr
        (by simpa only [poolPermutation.right_inverse, headPermutation.right_inverse] using feed)
    have oldPath := reach_map headPermutation.backward (fun a b edge =>
      (edgeInvariant (headPermutation.backward a) (headPermutation.backward b)).mpr
        (by simpa only [headPermutation.right_inverse] using edge)) path
    rw [headPermutation.left_inverse] at oldPath
    exact ⟨poolPermutation.backward pool, headPermutation.backward start, oldFeed, oldPath⟩

def PoolHeaderPermutationInvariant (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) (graph : PoolHeaderGraph P owner) : Prop :=
  (∀ tail head, graph.fst.val tail head ↔ graph.fst.val (tailPermutation.forward tail) (headPermutation.forward head)) ∧
  (∀ pool head, graph.snd pool head ↔ graph.snd (poolPermutation.forward pool) (headPermutation.forward head))

abbrev EquivariantPoolHeaderGraph (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  {graph : PoolHeaderGraph P owner // PoolHeaderPermutationInvariant owner tailPermutation headPermutation poolPermutation graph}

abbrev EquivariantReachablePoolHeaderGraph (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  {graph : EquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation // ∀ head, PoolHeaderReached graph.val head}

abbrev EquivariantExactPoolHeaderGraph (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) (required : I → Prop) :=
  {graph : EquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation // ∀ head, PoolHeaderReached graph.val head ↔ required head}

noncomputable def equivariantPoolHeaderGraphListing (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    FiniteListing (EquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation) :=
  subtypeListing (poolHeaderGraphListing pools tails heads owner) _

noncomputable def equivariantReachablePoolHeaderGraphListing (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    FiniteListing (EquivariantReachablePoolHeaderGraph owner tailPermutation headPermutation poolPermutation) :=
  subtypeListing (equivariantPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation) _

noncomputable def equivariantExactPoolHeaderGraphListing (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (required : I → Prop) : FiniteListing (EquivariantExactPoolHeaderGraph owner tailPermutation headPermutation poolPermutation required) :=
  subtypeListing (equivariantPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation) _

def equivariantPoolHeaderLabels (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    LabelIso (EquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation)
      (EquivariantAcyclicHeaderGraph owner tailPermutation headPermutation × InvariantPredicate (poolPermutation.product headPermutation)) where
  forward graph := (⟨graph.val.fst, graph.property.1⟩, ⟨fun pair => graph.val.snd pair.fst pair.snd, fun pair => graph.property.2 pair.fst pair.snd⟩)
  backward data := ⟨(data.fst.val, fun pool head => data.snd.val (pool, head)), data.fst.property, fun pool head => data.snd.property (pool, head)⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

theorem equivariant_pool_header_graph_count (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    finiteCardinality ⟨equivariantPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation⟩ =
      finiteCardinality ⟨equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation⟩ *
        finiteCardinality ⟨invariantPredicateListing (productListing pools heads) (poolPermutation.product headPermutation)⟩ := by
  let labels := equivariantPoolHeaderLabels owner tailPermutation headPermutation poolPermutation
  let core := equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation
  let feeds := invariantPredicateListing (productListing pools heads) (poolPermutation.product headPermutation)
  exact (cardinality_bijection _ ⟨productListing core feeds⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_product ⟨core⟩ ⟨feeds⟩ _)

theorem equivariant_pool_header_reached_invariant (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (graph : EquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation) (head : I) :
    PoolHeaderReached graph.val head ↔ PoolHeaderReached graph.val (headPermutation.forward head) :=
  pool_reached_permutation_invariant poolPermutation headPermutation (headerCondensation owner graph.val.fst.val) graph.val.snd
    (header_condensation_permutation_invariant owner tailPermutation headPermutation commutes graph.property.1) graph.property.2 head

/-- The reachable set is a proved invariant union of header cycles,
not an extra hypothesis attached to the reachable-subset split. -/
def equivariantPoolReachedPredicate (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (graph : EquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation) : InvariantPredicate headPermutation :=
  ⟨PoolHeaderReached graph.val, equivariant_pool_header_reached_invariant owner tailPermutation headPermutation poolPermutation commutes graph⟩

theorem equivariant_pool_header_cycle_kernel (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (poolCycles : FiniteListing C) (headCycles : FiniteListing D)
    (poolSizes : C → Nat) (poolPositive : ∀ c, 0 < poolSizes c) (headSizes : D → Nat) (headPositive : ∀ d, 0 < headSizes d)
    (poolAtlas : PermutationCycleAtlas poolPermutation poolSizes poolPositive)
    (headAtlas : PermutationCycleAtlas headPermutation headSizes headPositive) :
    finiteCardinality ⟨equivariantPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation⟩ =
      finiteCardinality ⟨equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation⟩ *
        2 ^ CycleEdgeKernel poolCycles headCycles poolSizes headSizes := by
  have kernel := (invariant_bipartite_edge_predicate_count pools heads poolPermutation headPermutation).symm.trans
    (invariant_bipartite_edge_cycle_kernel pools heads poolPermutation headPermutation poolCycles headCycles
      poolSizes poolPositive headSizes headPositive poolAtlas headAtlas)
  exact (equivariant_pool_header_graph_count pools tails heads owner tailPermutation headPermutation poolPermutation).trans
    (congrArg (fun number => finiteCardinality ⟨equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation⟩ * number) kernel)

end ReducibleFlow.Formal

