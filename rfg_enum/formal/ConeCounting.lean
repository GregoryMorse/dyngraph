module
public import ConeRootBit
public import TreeCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def coneRootChoicesListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) : FiniteListing (ConeRootChoices tree) :=
  productListing (treeLocalDataListing listing tree) (coneRootBitListing tree)

noncomputable def coneTreeLocalListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) : FiniteListing (ConeTreeLocalData tree) :=
  listingFromCover ((coneRootChoicesListing listing tree).elements.map rootChoicesToCone) (by
    intro cone
    exact List.mem_map.mpr ⟨coneToRootChoices cone,
      (coneRootChoicesListing listing tree).complete _, cone_root_choices_cone cone⟩)

theorem cone_tree_local_count_nontrivial {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (nontrivial : ∃ v, v ≠ h) :
    finiteCardinality ⟨coneTreeLocalListing listing tree⟩ =
      2 * finiteCardinality ⟨treeLocalDataListing listing tree⟩ := by
  rw [cardinality_bijection ⟨coneTreeLocalListing listing tree⟩ ⟨coneRootChoicesListing listing tree⟩
    coneToRootChoices rootChoicesToCone cone_root_choices_cone root_choices_cone_root_choices]
  have product : finiteCardinality ⟨coneRootChoicesListing listing tree⟩ =
      finiteCardinality ⟨treeLocalDataListing listing tree⟩ * finiteCardinality ⟨coneRootBitListing tree⟩ :=
    cardinality_product ⟨treeLocalDataListing listing tree⟩ ⟨coneRootBitListing tree⟩
      ⟨coneRootChoicesListing listing tree⟩
  rw [product, cone_root_bit_count_nontrivial tree nontrivial, Nat.mul_comm]

/-- The independent rooted-cone family, before the outside focus/target is chosen. -/
def RootedConeData (V : Type u) (h : V) :=
  Sigma (fun tree : RootedParentTree V h => ConeTreeLocalData tree)

noncomputable def rootedConeDataListing (listing : FiniteListing V) (h : V) :
    FiniteListing (RootedConeData V h) :=
  sigmaListing (rootedParentTreeListing listing h) (coneTreeLocalListing listing)

theorem sum_map_mul_left {A : Type u} (xs : List A) (weight : A → Nat) (factor : Nat) :
    (xs.map (fun a => factor * weight a)).sum = factor * (xs.map weight).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- The exact cone-root-bit doubling bridge to the actual flat graph family.
Embedding these independent cone objects is a separate recursive assembly proof. -/
theorem rooted_cone_count_double_flat (listing : FiniteListing V) (h : V)
    (nontrivial : ∃ v, v ≠ h) :
    finiteCardinality ⟨rootedConeDataListing listing h⟩ =
      2 * finiteCardinality ⟨validFlatGraphListing listing h⟩ := by
  have split : finiteCardinality ⟨rootedConeDataListing listing h⟩ =
      ((rootedParentTreeListing listing h).elements.map (fun tree =>
        finiteCardinality ⟨coneTreeLocalListing listing tree⟩)).sum :=
    cardinality_sigma (rootedParentTreeListing listing h)
      (fun tree => ⟨coneTreeLocalListing listing tree⟩) ⟨rootedConeDataListing listing h⟩
  have weights : (fun tree : RootedParentTree V h =>
      finiteCardinality ⟨coneTreeLocalListing listing tree⟩) =
      (fun tree => 2 * flatTreeWeight listing tree) := by
    funext tree
    exact (cone_tree_local_count_nontrivial listing tree nontrivial).trans
      (congrArg (2 * ·) (tree_local_data_count listing tree))
  calc
    finiteCardinality ⟨rootedConeDataListing listing h⟩ =
        ((rootedParentTreeListing listing h).elements.map (fun tree => 2 * flatTreeWeight listing tree)).sum :=
      split.trans (congrArg (fun weight => ((rootedParentTreeListing listing h).elements.map weight).sum) weights)
    _ = 2 * ((rootedParentTreeListing listing h).elements.map (flatTreeWeight listing)).sum :=
      sum_map_mul_left _ _ _
    _ = _ := congrArg (2 * ·) (flat_graph_tree_weighted_count listing h).symm

def singletonParentTree (h : V) (singleton : ∀ v, v = h) : RootedParentTree V h where
  parent := fun _ => h
  root := rfl
  acyclic := fun _ b edge _ => edge.1 (singleton b)
  flow := fun v => (singleton v).symm ▸ Reach.refl

def singletonRootedCone (h : V) (singleton : ∀ v, v = h) : RootedConeData V h :=
  ⟨singletonParentTree h singleton, {
    assemblies := fun p => discreteFocusAssembly (SiblingVertex (singletonParentTree h singleton) p)
    escape := fun _ => True
    childlessEscape := fun _ _ => True.intro }⟩

theorem rooted_cone_singleton_unique {h : V} (singleton : ∀ v, v = h) (cone : RootedConeData V h) :
    cone = singletonRootedCone h singleton := by
  obtain ⟨tree, inputs⟩ := cone
  have treeEq : tree = singletonParentTree h singleton := by
    apply rooted_parent_tree_ext
    funext v
    rw [singleton v, tree.root]
    rfl
  cases treeEq
  have inputsEq : inputs = (singletonRootedCone h singleton).snd := by
    apply cone_tree_local_data_ext
    · funext p
      exact focus_assembly_empty_unique
        (fun c : SiblingVertex (singletonParentTree h singleton) p => c.property.1 (singleton c.val)) _
    · funext v
      apply propext
      exact ⟨fun _ => True.intro,
        fun _ => inputs.childlessEscape v (fun c child => child.1 (singleton c))⟩
  cases inputsEq
  rfl

theorem rooted_cone_count_singleton (listing : FiniteListing V) (h : V) (singleton : ∀ v, v = h) :
    finiteCardinality ⟨rootedConeDataListing listing h⟩ = 1 := by
  rw [cardinality_bijection ⟨rootedConeDataListing listing h⟩ ⟨unitListing⟩
    (fun _ => ()) (fun _ => singletonRootedCone h singleton)
    (fun cone => (rooted_cone_singleton_unique singleton cone).symm) (fun value => by cases value; rfl)]
  exact cardinality_from_listing ⟨unitListing⟩ unitListing

end ReducibleFlow.Formal

