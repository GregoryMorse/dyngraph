module
public import GammaForestModels

/-! Exact bridges to the existing complete equivariant inverse-contraction proofs. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem gamma_parent_weight_bridge (parent : GammaNode) (childPeriod : Nat) :
    gammaParentWeight parent childPeriod = electionT2EqNativeParentWeight parent childPeriod := by
  unfold gammaParentWeight electionT2EqNativeParentWeight
  by_cases divides : childPeriod % parent.fst = 0 <;> simp [divides, Nat.one_shiftLeft]

def gammaAllowedTreeEquiv {V : Type} (root : V) (allowed : V → Prop) :
    AllowedParentTree V root allowed ≃ GammaTree V root allowed where
  toFun tree := ⟨tree.val.parent, tree.val.root, tree.val.acyclic, tree.val.flow,
    fun child different => tree.property _ _ ⟨different, rfl⟩⟩
  invFun tree := ⟨⟨tree.val, tree.property.1, tree.property.2.1, tree.property.2.2.1⟩, by
    intro parent child edge
    rw [edge.2]
    exact tree.property.2.2.2 child edge.1⟩
  left_inv := by rintro ⟨⟨parent, root, acyclic, flow⟩, allowed⟩; rfl
  right_inv := by rintro ⟨parent, properties⟩; rfl

theorem gamma_tree_weight_bridge {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (root : V) (tree : RootedParentTree V root) :
    gammaTreeWeight nodes root tree.parent = electionT2ComponentTreeEdgeProduct vertices
      (fun parent child => electionT2EqNativeParentWeight (nodes parent) (nodes child).fst) tree := by
  unfold gammaTreeWeight electionT2ComponentTreeEdgeProduct
  rw [listing_product (subtypeListing vertices (fun v => v ≠ root))]
  exact congrArg List.prod (List.map_congr_left (fun child _ =>
    gamma_parent_weight_bridge (nodes (tree.parent child.val)) (nodes child.val).fst))

theorem gamma_tree_sum_bridge {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (root : V) (allowed : V → Prop) :
    gammaTreeSum nodes root allowed =
      ((allowedParentTreeListing vertices root allowed).elements.map (fun tree =>
        electionT2ComponentTreeEdgeProduct vertices
          (fun parent child => electionT2EqNativeParentWeight (nodes parent) (nodes child).fst) tree.val)).sum := by
  classical
  let e := gammaAllowedTreeEquiv root allowed
  letI : Finite (AllowedParentTree V root allowed) := Finite.of_injective e e.injective
  letI := Fintype.ofFinite (AllowedParentTree V root allowed)
  letI := Fintype.ofFinite (GammaTree V root allowed)
  have moved : populationSum (fun tree : AllowedParentTree V root allowed =>
      gammaTreeWeight nodes root tree.val.parent) = gammaTreeSum nodes root allowed := by
    unfold populationSum gammaTreeSum
    exact Fintype.sum_equiv e _ _ (by intro tree; rfl)
  rw [← moved, listing_sum (allowedParentTreeListing vertices root allowed)]
  exact congrArg List.sum (List.map_congr_left (fun tree _ =>
    gamma_tree_weight_bridge vertices nodes root tree.val))

theorem gamma_determinant_bridge {V : Type} [Finite V] (vertices : FiniteListing V)
    (matrix : V → V → Int) : gammaDeterminant vertices matrix = electionT2Determinant vertices matrix := by
  letI := gamma_label_iso_finite V
  unfold gammaDeterminant electionT2Determinant electionT2DeterminantSign
  rw [listing_sum (labelIsoListing vertices)]
  exact congrArg List.sum (List.map_congr_left (fun permutation _ => by
    rw [listing_product vertices]))

theorem gamma_subtype_listing_values {V : Type} (vertices : FiniteListing V) (P : V → Prop) :
    (subtypeListing vertices P).elements.map Subtype.val =
      vertices.elements.filter (fun v => decide (P v)) := by
  classical
  change (uniqueList (subtypeVertices P vertices.elements)).map Subtype.val = _
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup P vertices.nodup), subtypeVertices_values]

theorem gamma_excluded_nonroot {V : Type} (choice : GammaChoice V)
    (v : {v : V // v ≠ choice.fst}) : gammaExcluded choice v.val ↔ ¬ choice.snd v := by
  constructor
  · rintro ⟨w, same, absent⟩
    exact (Subtype.ext same : w = v) ▸ absent
  · intro absent
    exact ⟨v, rfl, absent⟩

theorem gamma_root_not_excluded {V : Type} (choice : GammaChoice V) :
    ¬ gammaExcluded choice choice.fst := by
  rintro ⟨v, same, _⟩
  exact v.property same

/-- Two nested subtype filters enumerate exactly the corresponding original nodes. -/
theorem gamma_nonroot_filter {V : Type} (vertices : FiniteListing V) (root : V)
    (keep : {v : V // v ≠ root} → Prop) (selected : V → Prop)
    (agrees : ∀ v, keep v ↔ selected v.val) (rootAbsent : ¬ selected root) :
    (subtypeListing (remainingCycleListing vertices root) keep).elements.map
      (fun v => v.val.val) = vertices.elements.filter (fun v => decide (selected v)) := by
  classical
  have first := congrArg (List.map Subtype.val)
    (gamma_subtype_listing_values (remainingCycleListing vertices root) keep)
  simp only [List.map_map, Function.comp_def] at first
  rw [first]
  have mask : (fun v : {v : V // v ≠ root} => decide (keep v)) =
      (fun v => decide (selected v.val)) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using agrees v
  rw [mask]
  change List.map Subtype.val (List.filter
    ((fun v : V => decide (selected v)) ∘ Subtype.val) _) = _
  rw [← List.filter_map]
  change (List.map Subtype.val (subtypeListing vertices (fun v => v ≠ root)).elements).filter _ = _
  rw [gamma_subtype_listing_values, List.filter_filter]
  apply List.filter_congr
  intro v _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => h.1
  · intro chosen
    exact ⟨chosen, fun same => rootAbsent (same ▸ chosen)⟩

theorem gamma_retained_word_bridge {V : Type} (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V) :
    electionT2PhysicalChoiceRetainedWord vertices nodes choice =
      (electionT2ActualRetainedNonrootWord vertices choice.fst (gammaExcluded choice)).map nodes := by
  classical
  have same := gamma_nonroot_filter vertices choice.fst choice.snd
    (fun v => v ≠ choice.fst ∧ ¬ gammaExcluded choice v)
    (by
      intro v
      constructor
      · intro kept
        exact ⟨v.property, fun absent => ((gamma_excluded_nonroot choice v).mp absent) kept⟩
      · intro h
        by_contra absent
        exact h.2 ((gamma_excluded_nonroot choice v).mpr absent))
    (fun h => h.1 rfl)
  have mapped := congrArg (List.map nodes) same
  simpa [List.map_map, Function.comp_def, electionT2PhysicalChoiceRetainedWord,
    electionT2ActualRetainedNonrootWord] using mapped

theorem gamma_excluded_word_bridge {V : Type} (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V) :
    electionT2PhysicalChoiceExcludedWord vertices nodes choice =
      (electionT2ActualExcludedWord vertices (gammaExcluded choice)).map nodes := by
  classical
  have same := gamma_nonroot_filter vertices choice.fst (fun v => ¬ choice.snd v)
    (gammaExcluded choice) (fun v => (gamma_excluded_nonroot choice v).symm)
    (gamma_root_not_excluded choice)
  have mapped := congrArg (List.map nodes) same
  simpa [List.map_map, Function.comp_def, electionT2PhysicalChoiceExcludedWord,
    electionT2ActualExcludedWord] using mapped

/-- The mathematical block weight includes exactly the source tree, sign and returns. -/
theorem gamma_block_coefficient_bridge {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V)
    (periods : ∀ v, 0 < (nodes v).fst)
    (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d) :
    gammaBlockCoefficient vertices nodes choice =
      electionT2PhysicalChoiceSourceCoefficient vertices nodes choice := by
  classical
  have trees := election_t2_actual_ROOT_retained_excluded_SOURCE_tuple_RETURNS_ENTIRE_original_allowed_TREE_census
    vertices choice.fst (gammaExcluded choice) (gamma_root_not_excluded choice) nodes periods payloads
  rw [← gamma_retained_word_bridge vertices nodes choice,
    ← gamma_excluded_word_bridge vertices nodes choice] at trees
  rw [← gamma_tree_sum_bridge vertices nodes choice.fst (fun v => ¬ gammaExcluded choice v)] at trees
  have size : (electionT2PhysicalChoiceExcludedWord vertices nodes choice).length =
      Nat.card {v : {v : V // v ≠ choice.fst} // ¬ choice.snd v} := by
    unfold electionT2PhysicalChoiceExcludedWord
    rw [List.length_map, ← listing_nat_card]
  unfold gammaBlockCoefficient electionT2PhysicalChoiceSourceCoefficient
    electionT2EqSourceBlockExcludedSign electionT2EqSourceBlockReturns
  rw [trees, Option.getD_some, size]
  rfl

#print axioms gamma_tree_sum_bridge
#print axioms gamma_determinant_bridge
end ReducibleFlow.Statement
