module
public import EquivariantSinkCoReachGraphs
public import EquivariantReachableSetDecomposition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {I : Type v} {P : Type p}

theorem reaches_selected_permutation_invariant (permutation : LabelIso I I)
    (edges : I → I → Prop) (selected : I → Prop)
    (edgeInvariant : PermutationInvariant permutation edges)
    (selectedInvariant : ∀ head, selected head ↔ selected (permutation.forward head)) (head : I) :
    ReachesSelected edges selected head ↔ ReachesSelected edges selected (permutation.forward head) := by
  constructor
  · intro ⟨target, chosen, path⟩
    exact ⟨permutation.forward target, (selectedInvariant target).mp chosen,
      reach_map permutation.forward (fun a b edge => (edgeInvariant a b).mp edge) path⟩
  · intro ⟨target, chosen, path⟩
    have oldChosen := (selectedInvariant (permutation.backward target)).mpr
      (by simpa only [permutation.right_inverse] using chosen)
    have oldPath := reach_map permutation.backward (fun a b edge =>
      (edgeInvariant (permutation.backward a) (permutation.backward b)).mpr
        (by simpa only [permutation.right_inverse] using edge)) path
    rw [permutation.left_inverse] at oldPath
    exact ⟨permutation.backward target, oldChosen, oldPath⟩

theorem header_sink_targets_permutation_invariant (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ tail, owner (tailPermutation.forward tail) = headPermutation.forward (owner tail))
    (marks : InvariantPredicate tailPermutation) (head : I) :
    headerSinkTargets owner marks.val head ↔ headerSinkTargets owner marks.val (headPermutation.forward head) := by
  constructor
  · intro ⟨tail, same, marked⟩
    exact ⟨tailPermutation.forward tail, (commutes tail).trans (congrArg headPermutation.forward same),
      (marks.property tail).mp marked⟩
  · intro ⟨tail, same, marked⟩
    have next : headPermutation.forward (owner (tailPermutation.backward tail)) = headPermutation.forward head := by
      rw [← commutes, tailPermutation.right_inverse]
      exact same
    exact ⟨tailPermutation.backward tail, label_iso_injective headPermutation next,
      (marks.property (tailPermutation.backward tail)).mpr
        (by simpa only [tailPermutation.right_inverse] using marked)⟩

theorem equivariant_sink_pool_coreached_invariant (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ tail, owner (tailPermutation.forward tail) = headPermutation.forward (owner tail))
    (graph : EquivariantReachableSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation) (head : I) :
    SinkPoolCoReached (equivariantSinkPoolBase graph) head ↔
      SinkPoolCoReached (equivariantSinkPoolBase graph) (headPermutation.forward head) :=
  reaches_selected_permutation_invariant headPermutation _ _
    (header_condensation_permutation_invariant owner tailPermutation headPermutation commutes graph.fst.val.property.1)
    (header_sink_targets_permutation_invariant owner tailPermutation headPermutation commutes graph.snd) head

def equivariantSinkPoolCoReachedPredicate (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ tail, owner (tailPermutation.forward tail) = headPermutation.forward (owner tail))
    (graph : EquivariantReachableSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation) :
    InvariantPredicate headPermutation :=
  ⟨SinkPoolCoReached (equivariantSinkPoolBase graph),
    equivariant_sink_pool_coreached_invariant owner tailPermutation headPermutation poolPermutation commutes graph⟩

abbrev EquivariantExactCoReachSinkPoolHeaderGraph (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (required : InvariantPredicate headPermutation) :=
  {graph : EquivariantReachableSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation //
    ∀ head, SinkPoolCoReached (equivariantSinkPoolBase graph) head ↔ required.val head}

noncomputable def equivariantExactCoReachSinkPoolHeaderGraphListing (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (required : InvariantPredicate headPermutation) :
    FiniteListing (EquivariantExactCoReachSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation required) :=
  subtypeListing (equivariantReachableSinkPoolHeaderGraphListing pools tails heads owner
    tailPermutation headPermutation poolPermutation) _

abbrev EquivariantSinkCoReachSplit (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  Sigma (fun required : InvariantPredicate headPermutation =>
    EquivariantExactCoReachSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation required)

def equivariantSinkCoReachSplitLabels (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ tail, owner (tailPermutation.forward tail) = headPermutation.forward (owner tail)) :
    LabelIso (EquivariantReachableSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation)
      (EquivariantSinkCoReachSplit owner tailPermutation headPermutation poolPermutation) where
  forward graph := ⟨equivariantSinkPoolCoReachedPredicate owner tailPermutation headPermutation poolPermutation commutes graph,
    ⟨graph, fun _ => Iff.rfl⟩⟩
  backward data := data.snd.val
  left_inverse _ := rfl
  right_inverse data := by
    apply sigma_subtype_components_ext
      (fun (selected : InvariantPredicate headPermutation)
        (graph : EquivariantReachableSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation) =>
        ∀ head, SinkPoolCoReached (equivariantSinkPoolBase graph) head ↔ selected.val head)
    · apply Subtype.ext
      funext head
      exact propext (data.snd.property head)
    · rfl

/-- Every invariant sink-marked graph has exactly one invariant co-reaching
support, including the empty and full supports. -/
theorem equivariant_sink_pool_exact_coreached_sum (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ tail, owner (tailPermutation.forward tail) = headPermutation.forward (owner tail)) :
    finiteCardinality ⟨equivariantReachableSinkPoolHeaderGraphListing pools tails heads owner
      tailPermutation headPermutation poolPermutation⟩ =
      ((invariantPredicateListing heads headPermutation).elements.map (fun selected =>
        finiteCardinality ⟨equivariantExactCoReachSinkPoolHeaderGraphListing pools tails heads owner
          tailPermutation headPermutation poolPermutation selected⟩)).sum := by
  let labels := equivariantSinkCoReachSplitLabels owner tailPermutation headPermutation poolPermutation commutes
  let listing := sigmaListing (invariantPredicateListing heads headPermutation)
    (equivariantExactCoReachSinkPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation)
  exact (cardinality_bijection _ ⟨listing⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_sigma (invariantPredicateListing heads headPermutation)
      (fun selected => ⟨equivariantExactCoReachSinkPoolHeaderGraphListing pools tails heads owner
        tailPermutation headPermutation poolPermutation selected⟩) ⟨listing⟩)

end ReducibleFlow.Formal

