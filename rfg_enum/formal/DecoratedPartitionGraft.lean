module
public import GraftChildLabels
public import ConeCounting
public import FocusRelabeling

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Independent data at one recursion step: a pointed label partition,
one rooted cone structure per block, and one top focus/direct assembly. -/
structure DecoratedPartition (V : Type u) (h : V) where
  partition : PointedPartition V h
  trees : PartitionTrees partition
  cones : ∀ c : PartitionRoot partition, ConeTreeLocalData (trees c)
  top : FocusAssembly (PartitionRoot partition)

noncomputable def graftedCell {h : V} (inputs : DecoratedPartition V h) (v : V) :
    FocusAssembly (SiblingVertex (graftPartitionTree inputs.partition inputs.trees) v) := by
  classical
  exact if root : v = h then
    root.symm ▸ transportFocusAssembly (graftRootChildLabels inputs.partition inputs.trees) inputs.top
  else
    transportFocusAssembly
      (graftInternalChildLabels inputs.partition inputs.trees (partitionBlock inputs.partition v root) ⟨v, rfl⟩)
      ((inputs.cones (partitionBlock inputs.partition v root)).assemblies ⟨v, rfl⟩)

noncomputable def graftedEscape {h : V} (inputs : DecoratedPartition V h) (v : V) : Prop := by
  classical
  exact if root : v = h then False else
    (inputs.cones (partitionBlock inputs.partition v root)).escape ⟨v, rfl⟩

theorem grafted_escape_root {h : V} (inputs : DecoratedPartition V h) : ¬ graftedEscape inputs h := by
  classical
  simp [graftedEscape]

theorem grafted_childless_escape {h v : V} (inputs : DecoratedPartition V h) (different : v ≠ h)
    (childless : ∀ c, ¬ TreeChild (graftPartitionTree inputs.partition inputs.trees) v c) :
    graftedEscape inputs v := by
  classical
  let key := partitionBlock inputs.partition v different
  let label : PartitionFiber inputs.partition key := ⟨v, rfl⟩
  have fiberChildless : ∀ c, ¬ TreeChild (inputs.trees key) label c := by
    intro c child
    exact childless c.val ((graft_internal_child_iff inputs.partition inputs.trees key label c).mpr child)
  have selected := (inputs.cones key).childlessEscape label fiberChildless
  simpa only [graftedEscape, dif_neg different] using selected

/-- No extra validity certificate is assumed when joining the independent
blocks: the childless rule and all parent-tree facts are derived. -/
noncomputable def graftDecoratedLocals {h : V} (inputs : DecoratedPartition V h) :
    TreeLocalData (graftPartitionTree inputs.partition inputs.trees) where
  assemblies := graftedCell inputs
  escape := graftedEscape inputs
  rootEscape := grafted_escape_root inputs
  childlessEscape := fun _ different childless => grafted_childless_escape inputs different childless

noncomputable def graftDecoratedGrammar {h : V} (inputs : DecoratedPartition V h) : FlatGrammarData V h :=
  assembleTreeGrammar (graftDecoratedLocals inputs)

noncomputable def graftDecoratedGraph {h : V} (listing : FiniteListing V)
    (inputs : DecoratedPartition V h) : ValidFlatGraph V h :=
  grammarToFlatGraph listing.elements listing.complete (graftDecoratedGrammar inputs)

theorem decorated_graft_graph_valid {h : V} (listing : FiniteListing V) (inputs : DecoratedPartition V h) :
    Strong (graftDecoratedGraph listing inputs).val ∧
    Acyclic (deleteVertex (graftDecoratedGraph listing inputs).val h) ∧
    (∀ v, ¬ (graftDecoratedGraph listing inputs).val v v) ∧
    (∀ root, T1T2Collapse (graftDecoratedGraph listing inputs).val root) :=
  (graftDecoratedGraph listing inputs).property

end ReducibleFlow.Formal

