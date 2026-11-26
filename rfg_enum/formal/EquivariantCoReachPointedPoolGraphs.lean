module
public import EquivariantSinkCoReachSupport
public import PointedCoReachGraphs

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {I : Type v} {P : Type p}

abbrev EquivariantCoReachPointedPoolHeaderGraph (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (exit : I) :=
  {graph : EquivariantReachablePoolHeaderGraph owner tail head pool //
    ∀ i, Reach (headerCondensation owner graph.val.val.fst.val) i exit}

noncomputable def equivariantCoReachPointedPoolHeaderGraphListing (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (exit : I) :
    FiniteListing (EquivariantCoReachPointedPoolHeaderGraph owner tail head pool exit) :=
  subtypeListing (equivariantReachablePoolHeaderGraphListing pools tails heads owner tail head pool) _

abbrev FixedCoReachPointedPoolHeaderGraph (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (exit : I) :=
  {graph : CoReachPointedPoolHeaderGraph P owner exit //
    PoolHeaderPermutationInvariant owner tail head pool graph.val.val}

noncomputable def fixedCoReachPointedPoolHeaderGraphListing (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (exit : I) :
    FiniteListing (FixedCoReachPointedPoolHeaderGraph owner tail head pool exit) :=
  subtypeListing (coReachPointedPoolHeaderGraphListing pools tails heads owner exit) _

def equivariantCoReachPointedPoolLabels (owner : V → I) (tail : LabelIso V V)
    (head : LabelIso I I) (pool : LabelIso P P) (exit : I) :
    LabelIso (EquivariantCoReachPointedPoolHeaderGraph owner tail head pool exit)
      (FixedCoReachPointedPoolHeaderGraph owner tail head pool exit) where
  forward graph := ⟨⟨⟨graph.val.val.val, graph.val.property⟩, graph.property⟩, graph.val.val.property⟩
  backward graph := ⟨⟨⟨graph.val.val.val, graph.property⟩, graph.val.val.property⟩, graph.val.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem equivariant_coreach_pointed_pool_literal_count (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (exit : I) :
    finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit⟩ =
      finiteCardinality ⟨fixedCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit⟩ := by
  let labels := equivariantCoReachPointedPoolLabels owner tail head pool exit
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem equivariant_pointed_pool_coreached_invariant (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v))
    (exit : I) (fixed : head.forward exit = exit)
    (graph : EquivariantReachablePoolHeaderGraph owner tail head pool) (i : I) :
    Reach (headerCondensation owner graph.val.val.fst.val) i exit ↔
      Reach (headerCondensation owner graph.val.val.fst.val) (head.forward i) exit := by
  have chosen : ∀ i, i = exit ↔ head.forward i = exit := by
    intro i
    constructor
    · intro same
      rw [same, fixed]
    · intro same
      exact label_iso_injective head (same.trans fixed.symm)
  have paths := reaches_selected_permutation_invariant head _
    (fun i => i = exit)
    (header_condensation_permutation_invariant owner tail head commutes graph.val.property.1) chosen i
  exact (header_co_reaches_singleton_iff owner graph.val.val.fst.val exit i).symm.trans
    (paths.trans (header_co_reaches_singleton_iff owner graph.val.val.fst.val exit (head.forward i)))

def equivariantPointedPoolCoReachedPredicate (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v))
    (exit : I) (fixed : head.forward exit = exit)
    (graph : EquivariantReachablePoolHeaderGraph owner tail head pool) : InvariantPredicate head :=
  ⟨fun i => Reach (headerCondensation owner graph.val.val.fst.val) i exit,
    equivariant_pointed_pool_coreached_invariant owner tail head pool commutes exit fixed graph⟩

abbrev EquivariantExactCoReachPointedPoolHeaderGraph (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (exit : I)
    (required : InvariantPredicate head) :=
  {graph : EquivariantReachablePoolHeaderGraph owner tail head pool //
    ∀ i, Reach (headerCondensation owner graph.val.val.fst.val) i exit ↔ required.val i}

noncomputable def equivariantExactCoReachPointedPoolHeaderGraphListing (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (exit : I)
    (required : InvariantPredicate head) :
    FiniteListing (EquivariantExactCoReachPointedPoolHeaderGraph owner tail head pool exit required) :=
  subtypeListing (equivariantReachablePoolHeaderGraphListing pools tails heads owner tail head pool) _

abbrev EquivariantPointedCoReachSplit (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (exit : I) :=
  Sigma (fun required : InvariantPredicate head =>
    EquivariantExactCoReachPointedPoolHeaderGraph owner tail head pool exit required)

def equivariantPointedCoReachSplitLabels (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v))
    (exit : I) (fixed : head.forward exit = exit) :
    LabelIso (EquivariantReachablePoolHeaderGraph owner tail head pool)
      (EquivariantPointedCoReachSplit owner tail head pool exit) where
  forward graph := ⟨equivariantPointedPoolCoReachedPredicate owner tail head pool commutes exit fixed graph,
    ⟨graph, fun _ => Iff.rfl⟩⟩
  backward data := data.snd.val
  left_inverse _ := rfl
  right_inverse data := by
    apply sigma_subtype_components_ext
      (fun (required : InvariantPredicate head) (graph : EquivariantReachablePoolHeaderGraph owner tail head pool) =>
        ∀ i, Reach (headerCondensation owner graph.val.val.fst.val) i exit ↔ required.val i)
    · apply Subtype.ext
      funext i
      exact propext (data.snd.property i)
    · rfl

theorem equivariant_pointed_pool_exact_coreached_sum (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v))
    (exit : I) (fixed : head.forward exit = exit) :
    finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner tail head pool⟩ =
      ((invariantPredicateListing heads head).elements.map (fun required =>
        finiteCardinality ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools tails heads owner
          tail head pool exit required⟩)).sum := by
  let labels := equivariantPointedCoReachSplitLabels owner tail head pool commutes exit fixed
  let listing := sigmaListing (invariantPredicateListing heads head)
    (equivariantExactCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit)
  exact (cardinality_bijection _ ⟨listing⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_sigma (invariantPredicateListing heads head)
      (fun required => ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit required⟩)
      ⟨listing⟩)

theorem equivariant_exact_pointed_pool_exit_inside {owner : V → I} {tail : LabelIso V V}
    {head : LabelIso I I} {pool : LabelIso P P} {exit : I} {required : InvariantPredicate head}
    (graph : EquivariantExactCoReachPointedPoolHeaderGraph owner tail head pool exit required) : required.val exit :=
  (graph.property exit).mp Reach.refl

theorem equivariant_exact_pointed_pool_missing_exit_zero (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (exit : I)
    (required : InvariantPredicate head) (missing : ¬ required.val exit) :
    finiteCardinality ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit required⟩ = 0 :=
  cardinality_empty _ (fun graph => missing (equivariant_exact_pointed_pool_exit_inside graph))

end ReducibleFlow.Formal

