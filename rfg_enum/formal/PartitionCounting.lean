module
public import DecoratedPartitionBijection

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def PointedPartitionCode (V : Type u) (h : V) := {owner : V → V //
  owner h = h ∧ (∀ v, v ≠ h → owner v ≠ h) ∧ (∀ v, owner (owner v) = owner v)}

def codeToPointedPartition {h : V} (code : PointedPartitionCode V h) : PointedPartition V h :=
  ⟨code.val, code.property.1, code.property.2.1, code.property.2.2⟩

def pointedPartitionToCode {h : V} (partition : PointedPartition V h) : PointedPartitionCode V h :=
  ⟨partition.owner, partition.root, partition.noRoot, partition.idempotent⟩

theorem partition_code_partition {h : V} (partition : PointedPartition V h) :
    codeToPointedPartition (pointedPartitionToCode partition) = partition := by
  cases partition
  rfl

noncomputable def pointedPartitionListing (listing : FiniteListing V) (h : V) :
    FiniteListing (PointedPartition V h) :=
  let codes : FiniteListing (PointedPartitionCode V h) := subtypeListing (functionListing listing listing h) _
  listingFromCover (codes.elements.map codeToPointedPartition) (by
    intro partition
    exact List.mem_map.mpr ⟨pointedPartitionToCode partition, codes.complete _, partition_code_partition partition⟩)

noncomputable def partitionRootListing {h : V} (listing : FiniteListing V) (partition : PointedPartition V h) :
    FiniteListing (PartitionRoot partition) := subtypeListing listing _

noncomputable def partitionFiberListing {h : V} (listing : FiniteListing V) (partition : PointedPartition V h)
    (c : PartitionRoot partition) : FiniteListing (PartitionFiber partition c) := subtypeListing listing _

def starParentTree (h : V) : RootedParentTree V h where
  parent := fun _ => h
  root := rfl
  acyclic := by
    intro a b edge back
    have aNotRoot : a ≠ h := by
      cases back with
      | refl => exact edge.1
      | tail _ last => exact last.1
    exact aNotRoot edge.2
  flow := by
    intro v
    classical
    by_cases root : v = h
    · exact root.symm ▸ Reach.refl
    · exact reach_edge ⟨root, rfl⟩

def starRootedCone (h : V) : RootedConeData V h :=
  ⟨starParentTree h, {
    assemblies := fun p => discreteFocusAssembly (SiblingVertex (starParentTree h) p)
    escape := fun _ => True
    childlessEscape := fun _ _ => True.intro }⟩

def PartitionConeChoices {h : V} (partition : PointedPartition V h) :=
  (∀ c : PartitionRoot partition, RootedConeData (PartitionFiber partition c) (partitionFiberRoot partition c)) ×
    FocusAssembly (PartitionRoot partition)

def AllPartitionChoices (V : Type u) (h : V) :=
  Sigma (fun partition : PointedPartition V h => PartitionConeChoices partition)

def decoratedToPartitionChoices {h : V} (inputs : DecoratedPartition V h) : AllPartitionChoices V h :=
  ⟨inputs.partition, (fun c => ⟨inputs.trees c, inputs.cones c⟩), inputs.top⟩

def partitionChoicesToDecorated {h : V} (choices : AllPartitionChoices V h) : DecoratedPartition V h where
  partition := choices.fst
  trees := fun c => (choices.snd.fst c).fst
  cones := fun c => (choices.snd.fst c).snd
  top := choices.snd.snd

theorem choices_decorated_choices {h : V} (choices : AllPartitionChoices V h) :
    decoratedToPartitionChoices (partitionChoicesToDecorated choices) = choices := by
  obtain ⟨partition, cones, top⟩ := choices
  rfl

theorem decorated_choices_decorated {h : V} (inputs : DecoratedPartition V h) :
    partitionChoicesToDecorated (decoratedToPartitionChoices inputs) = inputs := by
  cases inputs
  rfl

noncomputable def partitionConesListing {h : V} (listing : FiniteListing V) (partition : PointedPartition V h) :
    FiniteListing (∀ c : PartitionRoot partition,
      RootedConeData (PartitionFiber partition c) (partitionFiberRoot partition c)) :=
  piListing (partitionRootListing listing partition)
    (fun c => rootedConeDataListing (partitionFiberListing listing partition c) (partitionFiberRoot partition c))
    (fun c => starRootedCone (partitionFiberRoot partition c))

noncomputable def partitionConeChoicesListing {h : V} (listing : FiniteListing V)
    (partition : PointedPartition V h) : FiniteListing (PartitionConeChoices partition) :=
  productListing (partitionConesListing listing partition)
    (focusAssemblyListing (partitionRootListing listing partition))

noncomputable def allPartitionChoicesListing (listing : FiniteListing V) (h : V) :
    FiniteListing (AllPartitionChoices V h) :=
  sigmaListing (pointedPartitionListing listing h) (partitionConeChoicesListing listing)

noncomputable def partitionConeWeight {h : V} (listing : FiniteListing V) (partition : PointedPartition V h) : Nat :=
  ((partitionRootListing listing partition).elements.map (fun c =>
    finiteCardinality ⟨rootedConeDataListing (partitionFiberListing listing partition c)
      (partitionFiberRoot partition c)⟩)).prod *
    finiteCardinality ⟨focusAssemblyListing (partitionRootListing listing partition)⟩

theorem partition_cone_choices_count {h : V} (listing : FiniteListing V) (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionConeChoicesListing listing partition⟩ = partitionConeWeight listing partition := by
  have product : finiteCardinality ⟨partitionConeChoicesListing listing partition⟩ =
      finiteCardinality ⟨partitionConesListing listing partition⟩ *
        finiteCardinality ⟨focusAssemblyListing (partitionRootListing listing partition)⟩ :=
    cardinality_product ⟨partitionConesListing listing partition⟩
      ⟨focusAssemblyListing (partitionRootListing listing partition)⟩
      ⟨partitionConeChoicesListing listing partition⟩
  have independent : finiteCardinality ⟨partitionConesListing listing partition⟩ =
      ((partitionRootListing listing partition).elements.map (fun c =>
        finiteCardinality ⟨rootedConeDataListing (partitionFiberListing listing partition c)
          (partitionFiberRoot partition c)⟩)).prod :=
    cardinality_pi (partitionRootListing listing partition)
      (fun c => ⟨rootedConeDataListing (partitionFiberListing listing partition c) (partitionFiberRoot partition c)⟩)
      (fun c => starRootedCone (partitionFiberRoot partition c)) ⟨partitionConesListing listing partition⟩
  exact product.trans (congrArg (fun count => count *
    finiteCardinality ⟨focusAssemblyListing (partitionRootListing listing partition)⟩) independent)

/-- The actual flat graphs are counted by independent decorated blocks of
a pointed partition. Each block includes its root bit, and the top focus
assembly has no extra escape-bit factor. -/
theorem flat_graph_partition_weighted_count (listing : FiniteListing V) (h : V) :
    finiteCardinality ⟨validFlatGraphListing listing h⟩ =
      ((pointedPartitionListing listing h).elements.map (partitionConeWeight listing)).sum := by
  calc
    finiteCardinality ⟨validFlatGraphListing listing h⟩ =
        finiteCardinality ⟨decoratedPartitionListing listing h⟩ := flat_graph_decorated_partition_count listing h
    _ = finiteCardinality ⟨allPartitionChoicesListing listing h⟩ :=
      cardinality_bijection _ _ decoratedToPartitionChoices partitionChoicesToDecorated
        decorated_choices_decorated choices_decorated_choices
    _ = ((pointedPartitionListing listing h).elements.map (fun partition =>
        finiteCardinality ⟨partitionConeChoicesListing listing partition⟩)).sum :=
      cardinality_sigma (pointedPartitionListing listing h)
        (fun partition => ⟨partitionConeChoicesListing listing partition⟩) ⟨allPartitionChoicesListing listing h⟩
    _ = _ := congrArg (fun weight => ((pointedPartitionListing listing h).elements.map weight).sum)
      (funext (partition_cone_choices_count listing))

end ReducibleFlow.Formal

