module
public import DecoratedGraftRecovery

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem tree_local_grammar_injective {h : V} (listing : FiniteListing V)
    {tree : RootedParentTree V h} {first second : TreeLocalData tree}
    (same : assembleTreeGrammar first = assembleTreeGrammar second) : first = second := by
  have lifted := congrArg (grammarToAllTreeLocal listing) same
  have pairs : (Sigma.mk tree first : AllTreeLocalData V h) = Sigma.mk tree second :=
    (all_tree_grammar_all_tree listing ⟨tree, first⟩).symm.trans
      (lifted.trans (all_tree_grammar_all_tree listing ⟨tree, second⟩))
  exact eq_of_heq (Sigma.mk.inj pairs).2

theorem graft_fixed_partition_trees_injective {h : V} (partition : PointedPartition V h)
    (first second : PartitionTrees partition)
    (same : (graftPartitionTree partition first).parent = (graftPartitionTree partition second).parent) :
    first = second := by
  classical
  funext c
  apply parent_tree_ext
  funext v
  by_cases root : v = partitionFiberRoot partition c
  · subst v
    exact (first c).root.trans (second c).root.symm
  · apply Subtype.ext
    exact (graft_parent_internal partition first c v root).symm.trans
      ((congrFun same v.val).trans (graft_parent_internal partition second c v root))

theorem decorated_graft_partition_recovery {h : V} (listing : FiniteListing V)
    (inputs : DecoratedPartition V h) :
    canonicalTreePartition listing (graftDecoratedGrammar inputs).tree = inputs.partition :=
  canonical_graft_partition listing inputs.partition inputs.trees

theorem decorated_graft_partition_injective {h : V} (listing : FiniteListing V)
    {first second : DecoratedPartition V h}
    (same : graftDecoratedGrammar first = graftDecoratedGrammar second) : first.partition = second.partition :=
  (decorated_graft_partition_recovery listing first).symm.trans
    ((congrArg (fun data : FlatGrammarData V h => canonicalTreePartition listing data.tree) same).trans
      (decorated_graft_partition_recovery listing second))

theorem grafted_root_cell {h : V} (inputs : DecoratedPartition V h) :
    graftedCell inputs h = transportFocusAssembly (graftRootChildLabels inputs.partition inputs.trees) inputs.top := by
  classical
  unfold graftedCell
  rw [dif_pos rfl]

theorem focus_assembly_transport_injective {W : Type u} (iso : LabelIso V W)
    {first second : FocusAssembly V}
    (same : transportFocusAssembly iso first = transportFocusAssembly iso second) : first = second :=
  (focus_assembly_transport_roundtrip iso first).symm.trans
    ((congrArg (transportFocusAssembly iso.symm) same).trans (focus_assembly_transport_roundtrip iso second))

theorem grafted_fiber_cell {h : V} (inputs : DecoratedPartition V h)
    (c : PartitionRoot inputs.partition) (p : PartitionFiber inputs.partition c) :
    graftedCell inputs p.val =
      transportFocusAssembly (graftInternalChildLabels inputs.partition inputs.trees c p)
        ((inputs.cones c).assemblies p) := by
  classical
  have different := partition_fiber_ne_root inputs.partition c p
  have general : ∀ (d : PartitionRoot inputs.partition) (member : inputs.partition.owner p.val = d.val),
      transportFocusAssembly (graftInternalChildLabels inputs.partition inputs.trees d ⟨p.val, member⟩)
        ((inputs.cones d).assemblies ⟨p.val, member⟩) =
      transportFocusAssembly (graftInternalChildLabels inputs.partition inputs.trees c p)
        ((inputs.cones c).assemblies p) := by
    intro d member
    have keys : d = c := Subtype.ext (member.symm.trans p.property)
    cases keys
    rfl
  unfold graftedCell
  rw [dif_neg different]
  exact general _ rfl

theorem grafted_fiber_escape {h : V} (inputs : DecoratedPartition V h)
    (c : PartitionRoot inputs.partition) (p : PartitionFiber inputs.partition c) :
    graftedEscape inputs p.val = (inputs.cones c).escape p := by
  classical
  have different := partition_fiber_ne_root inputs.partition c p
  have general : ∀ (d : PartitionRoot inputs.partition) (member : inputs.partition.owner p.val = d.val),
      (inputs.cones d).escape ⟨p.val, member⟩ = (inputs.cones c).escape p := by
    intro d member
    have keys : d = c := Subtype.ext (member.symm.trans p.property)
    cases keys
    rfl
  unfold graftedEscape
  rw [dif_neg different]
  exact general _ rfl

/-- The independent partition, every block tree, all cone cells and root
bits, and the top cell are recovered from the grafted grammar. -/
theorem decorated_graft_grammar_injective {h : V} (listing : FiniteListing V)
    {first second : DecoratedPartition V h}
    (same : graftDecoratedGrammar first = graftDecoratedGrammar second) : first = second := by
  obtain ⟨firstPartition, firstTrees, firstCones, firstTop⟩ := first
  obtain ⟨secondPartition, secondTrees, secondCones, secondTop⟩ := second
  have partitions : firstPartition = secondPartition := decorated_graft_partition_injective listing same
  cases partitions
  have parents := congrArg (fun data : FlatGrammarData V h => data.tree.parent) same
  have trees : firstTrees = secondTrees := graft_fixed_partition_trees_injective firstPartition _ _ parents
  cases trees
  have locals := tree_local_grammar_injective listing same
  have cellEq := congrArg TreeLocalData.assemblies locals
  have escapeEq := congrArg TreeLocalData.escape locals
  have cones : firstCones = secondCones := by
    funext c
    apply cone_tree_local_data_ext
    · funext p
      have cells := congrFun cellEq p.val
      change graftedCell ⟨firstPartition, firstTrees, firstCones, firstTop⟩ p.val =
        graftedCell ⟨firstPartition, firstTrees, secondCones, secondTop⟩ p.val at cells
      rw [grafted_fiber_cell ⟨firstPartition, firstTrees, firstCones, firstTop⟩ c p,
        grafted_fiber_cell ⟨firstPartition, firstTrees, secondCones, secondTop⟩ c p] at cells
      exact focus_assembly_transport_injective _ cells
    · funext p
      have escaped := congrFun escapeEq p.val
      change graftedEscape ⟨firstPartition, firstTrees, firstCones, firstTop⟩ p.val =
        graftedEscape ⟨firstPartition, firstTrees, secondCones, secondTop⟩ p.val at escaped
      rw [grafted_fiber_escape ⟨firstPartition, firstTrees, firstCones, firstTop⟩ c p,
        grafted_fiber_escape ⟨firstPartition, firstTrees, secondCones, secondTop⟩ c p] at escaped
      exact escaped
  cases cones
  have top : firstTop = secondTop := by
    have cells := congrFun cellEq h
    change graftedCell ⟨firstPartition, firstTrees, firstCones, firstTop⟩ h =
      graftedCell ⟨firstPartition, firstTrees, firstCones, secondTop⟩ h at cells
    rw [grafted_root_cell, grafted_root_cell] at cells
    exact focus_assembly_transport_injective _ cells
  cases top
  rfl

end ReducibleFlow.Formal

