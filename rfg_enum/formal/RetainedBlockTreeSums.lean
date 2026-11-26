module
public import WeightedPrueferTrees

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev RetainedRootTreeChoice (V : Type u) (allowed : V → Prop) :=
  Sigma (fun root : {v : V // allowed v} => AllowedParentTree V root.val allowed)

noncomputable def retainedRootTreeListing (vertices : FiniteListing V) (allowed : V → Prop) :
    FiniteListing (RetainedRootTreeChoice V allowed) :=
  sigmaListing (subtypeListing vertices allowed)
    (fun root => allowedParentTreeListing vertices root.val allowed)

noncomputable def retainedRootTreeWeight (vertices : FiniteListing V) (capacity returns : V → Nat)
    {allowed : V → Prop} (choice : RetainedRootTreeChoice V allowed) : Nat :=
  treeParentWeight vertices capacity choice.snd.val * returns choice.fst.val

/-- Sum over the distinguished root as well as all actual rooted trees.
This is the unsigned retained-subset factor in the block kernel. -/
theorem weighted_retained_root_tree_sum (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (capacity returns : V → Nat) (allowed : V → Prop) :
    ((retainedRootTreeListing vertices allowed).elements.map
      (retainedRootTreeWeight vertices capacity returns)).sum =
      (((subtypeListing vertices allowed).elements.map (fun v => capacity v.val)).sum ^
        (vertices.elements.length - 2)) *
      (((subtypeListing vertices allowed).elements.map (fun root => capacity root.val * returns root.val)).sum) := by
  let roots := subtypeListing vertices allowed
  let power := (roots.elements.map (fun v => capacity v.val)).sum ^ (vertices.elements.length - 2)
  have split := weighted_sigma_sum roots (fun root => allowedParentTreeListing vertices root.val allowed)
    (retainedRootTreeWeight vertices capacity returns)
  have row : ∀ root : {v // allowed v},
      ((allowedParentTreeListing vertices root.val allowed).elements.map (fun tree =>
        treeParentWeight vertices capacity tree.val * returns root.val)).sum =
        power * (capacity root.val * returns root.val) := by
    intro root
    have factors := sum_map_mul_right_nat (allowedParentTreeListing vertices root.val allowed).elements
      (returns root.val) (fun tree => treeParentWeight vertices capacity tree.val)
    have trees := weighted_pruefer_forbidden_parents vertices size capacity allowed root.property
    refine factors.trans ?_
    rw [trees]
    change capacity root.val * power * returns root.val = _
    rw [Nat.mul_assoc, Nat.mul_left_comm]
  refine split.trans ?_
  change (roots.elements.map (fun root =>
    ((allowedParentTreeListing vertices root.val allowed).elements.map (fun tree =>
      treeParentWeight vertices capacity tree.val * returns root.val)).sum)).sum =
    power * (roots.elements.map (fun root => capacity root.val * returns root.val)).sum
  rw [show (roots.elements.map (fun root =>
      ((allowedParentTreeListing vertices root.val allowed).elements.map (fun tree =>
        treeParentWeight vertices capacity tree.val * returns root.val)).sum)).sum =
      (roots.elements.map (fun root => power * (capacity root.val * returns root.val))).sum
      from congrArg List.sum (List.map_congr_left (fun root _ => row root))]
  exact sum_map_mul_left_nat _ _ _

noncomputable def retainedBlockTotalMass (vertices : FiniteListing V) (mass : V → Nat)
    (allowed : V → Prop) : Nat :=
  ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).sum

/-- The manuscript's Q_C^(a-2) * sum_r q_r 2^(t_C-w_r)
is an evaluated sum over the retained-root tree family, not an
independently stipulated count. Empty retained sets give zero. -/
theorem retained_root_tree_mass_sum (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (mass : V → Nat) (allowed : V → Prop) :
    ((retainedRootTreeListing vertices allowed).elements.map
      (retainedRootTreeWeight vertices (fun v => 2 ^ mass v - 1)
        (fun root => 2 ^ (retainedBlockTotalMass vertices mass allowed - mass root)))).sum =
      (((subtypeListing vertices allowed).elements.map (fun v => 2 ^ mass v.val - 1)).sum ^
        (vertices.elements.length - 2)) *
      (((subtypeListing vertices allowed).elements.map (fun root =>
        (2 ^ mass root.val - 1) * 2 ^ (retainedBlockTotalMass vertices mass allowed - mass root.val))).sum) :=
  weighted_retained_root_tree_sum vertices size _ _ allowed

end ReducibleFlow.Formal

