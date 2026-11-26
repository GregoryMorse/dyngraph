module
public import StrongSetRelations
public import UnrootedPartitionListings
public import FinitePiBoundary

@[expose] public section

/-! Both inverse maps for the whole literal SCC-discrete graph family,
with complete listings of arbitrary partitions and independent strong atoms. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev StrongSetGraph (V : Type u) (loops : Bool) :=
  {E : V → V → Prop // sccSourceDiscreteFamily loops E}

def strongSetExtract {loops : Bool} (graph : StrongSetGraph V loops) : StrongSetAssembly V loops where
  partition := sccSetoid graph.val
  atoms C := ⟨componentRelation graph.val C, component_relation_strong graph.val C, by
    cases loops with
    | true => trivial
    | false => exact fun v => graph.property.1 v.val⟩

def strongSetReconstruct {loops : Bool} (data : StrongSetAssembly V loops) : StrongSetGraph V loops :=
  ⟨data.relation, strong_set_discrete_family data⟩

theorem strong_set_extract_relation {loops : Bool} (graph : StrongSetGraph V loops) :
    (strongSetExtract graph).relation = graph.val := by
  funext a b
  apply propext
  constructor
  · rintro ⟨C, x, y, first, second, edge⟩
    exact first ▸ second ▸ edge
  · intro edge
    let C := componentOf graph.val a
    let x : PartitionBlock (sccSetoid graph.val) C := ⟨a, rfl⟩
    let y : PartitionBlock (sccSetoid graph.val) C :=
      ⟨b, (component_eq_iff.mpr (graph.property.2 a b edge)).symm⟩
    exact ⟨C, x, y, rfl, rfl, edge⟩

theorem strong_set_relation_injective {loops : Bool} (first second : StrongSetAssembly V loops)
    (same : first.relation = second.relation) : first = second := by
  have partitions : first.partition = second.partition :=
    (strong_set_canonical_partition first).symm.trans
      ((congrArg sccSetoid same).trans (strong_set_canonical_partition second))
  obtain ⟨firstPartition, firstAtoms⟩ := first
  obtain ⟨secondPartition, secondAtoms⟩ := second
  dsimp only at partitions
  subst secondPartition
  have atomsSame : firstAtoms = secondAtoms := by
    funext C
    apply Subtype.ext
    funext a b
    apply propext
    have firstLocal := strong_set_local_iff (StrongSetAssembly.mk firstPartition firstAtoms) C a b
    have secondLocal := strong_set_local_iff (StrongSetAssembly.mk firstPartition secondAtoms) C a b
    exact firstLocal.symm.trans ((congrArg (fun relation => relation a.val b.val) same) ▸ secondLocal)
  subst secondAtoms
  rfl

theorem strong_set_graph_roundtrip {loops : Bool} (graph : StrongSetGraph V loops) :
    strongSetReconstruct (strongSetExtract graph) = graph :=
  Subtype.ext (strong_set_extract_relation graph)

theorem strong_set_atoms_roundtrip {loops : Bool} (data : StrongSetAssembly V loops) :
    strongSetExtract (strongSetReconstruct data) = data :=
  strong_set_relation_injective _ data (strong_set_extract_relation (strongSetReconstruct data))

def strongSetGraphLabels (V : Type u) (loops : Bool) :
    LabelIso (StrongSetGraph V loops) (StrongSetAssembly V loops) where
  forward := strongSetExtract
  backward := strongSetReconstruct
  left_inverse := strong_set_graph_roundtrip
  right_inverse := strong_set_atoms_roundtrip

abbrev StrongSetPartitionData (V : Type u) (loops : Bool) :=
  Sigma (fun partition : Setoid V => StrongSetAtoms partition loops)

def strongSetPartitionLabels (V : Type u) (loops : Bool) :
    LabelIso (StrongSetAssembly V loops) (StrongSetPartitionData V loops) where
  forward data := ⟨data.partition, data.atoms⟩
  backward data := ⟨data.fst, data.snd⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def strongSetAtomListing (vertices : FiniteListing V) (loops : Bool) :
    FiniteListing (StrongSetAtom V loops) :=
  subtypeListing (relationListing vertices.elements vertices.complete) (fun E => Strong E ∧ sccSourceLoopFamily loops E)

noncomputable def strongSetAtomsListing (vertices : FiniteListing V) (loops : Bool) (partition : Setoid V) :
    FiniteListing (StrongSetAtoms partition loops) :=
  generalPiListing (quotientListing vertices partition)
    (fun C => strongSetAtomListing (partitionBlockListing vertices partition C) loops)

noncomputable def strongSetPartitionDataListing (vertices : FiniteListing V) (loops : Bool) :
    FiniteListing (StrongSetPartitionData V loops) :=
  sigmaListing (unrootedPartitionListing vertices) (strongSetAtomsListing vertices loops)

noncomputable def strongSetAssemblyListing (vertices : FiniteListing V) (loops : Bool) :
    FiniteListing (StrongSetAssembly V loops) :=
  let codes := strongSetPartitionDataListing vertices loops
  let labels := strongSetPartitionLabels V loops
  listingFromCover (codes.elements.map labels.backward) (fun data =>
    List.mem_map.mpr ⟨labels.forward data, codes.complete _, labels.left_inverse data⟩)

noncomputable def strongSetGraphListing (vertices : FiniteListing V) (loops : Bool) :
    FiniteListing (StrongSetGraph V loops) :=
  subtypeListing (relationListing vertices.elements vertices.complete) (sccSourceDiscreteFamily loops)

theorem strong_set_whole_cardinality (vertices : FiniteListing V) (loops : Bool) :
    finiteCardinality ⟨strongSetGraphListing vertices loops⟩ =
      finiteCardinality ⟨strongSetAssemblyListing vertices loops⟩ :=
  cardinality_bijection _ _ (strongSetGraphLabels V loops).forward
    (strongSetGraphLabels V loops).backward (strongSetGraphLabels V loops).left_inverse
    (strongSetGraphLabels V loops).right_inverse


theorem strong_set_whole_partition_product (vertices : FiniteListing V) (loops : Bool) :
    finiteCardinality ⟨strongSetGraphListing vertices loops⟩ =
      ((unrootedPartitionListing vertices).elements.map (fun partition =>
        ((quotientListing vertices partition).elements.map (fun C =>
          finiteCardinality ⟨strongSetAtomListing (partitionBlockListing vertices partition C) loops⟩)).prod)).sum := by
  have assemblyData := cardinality_bijection ⟨strongSetAssemblyListing vertices loops⟩
    ⟨strongSetPartitionDataListing vertices loops⟩ (strongSetPartitionLabels V loops).forward
    (strongSetPartitionLabels V loops).backward (strongSetPartitionLabels V loops).left_inverse
    (strongSetPartitionLabels V loops).right_inverse
  have partitionSum := cardinality_sigma (unrootedPartitionListing vertices)
    (fun partition => ⟨strongSetAtomsListing vertices loops partition⟩)
    ⟨strongSetPartitionDataListing vertices loops⟩
  have rows := congrArg List.sum (List.map_congr_left
    (l := (unrootedPartitionListing vertices).elements) (fun partition _ =>
      cardinality_pi_general (quotientListing vertices partition)
        (fun C => ⟨strongSetAtomListing (partitionBlockListing vertices partition C) loops⟩)
        ⟨strongSetAtomsListing vertices loops partition⟩))
  exact (strong_set_whole_cardinality vertices loops).trans
    (assemblyData.trans (partitionSum.trans rows))

end ReducibleFlow.Formal

