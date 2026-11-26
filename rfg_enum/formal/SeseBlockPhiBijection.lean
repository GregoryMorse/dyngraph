module
public import SesePhiSubstitutionValidity

@[expose] public section

/-! Complete literal block/Phi substitution maps. Only the flat outer
return pair and independent proper blocks are supplied; both actual block
validity and the unique physical exit are derived. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def SeseBlockPhiCellData {h : V} (partition : PointedPartition V h) :=
  FlatReturnPair (SesePartitionAtom partition) (sesePartitionRoot partition) × SeseIndependentBlocks partition

def SeseBlockPhiAssembly (V : Type u) (h : V) :=
  Sigma (fun partition : PointedPartition V h => SeseBlockPhiCellData partition)

noncomputable def seseBlockPhiAssemblyBase {h : V} (data : SeseBlockPhiAssembly V h) :
    SeseNormalizedAssembly V h :=
  ⟨data.fst, joinSeseIndependentCells (data.snd.1.val.1, data.snd.2)⟩

noncomputable def compileSeseBlockPhiAssembly (vertices : FiniteListing V) {h : V}
    (data : SeseBlockPhiAssembly V h) : SeseFixedHeaderBlock V h :=
  ⟨(seseNormalizedRelation (seseBlockPhiAssemblyBase data),
      ((seseBlockPhiAssemblyBase data).snd.val.2.1 data.snd.1.val.2).val),
    sese_normalized_relation_loopless (seseBlockPhiAssemblyBase data),
    sese_normalized_relation_strong (seseBlockPhiAssemblyBase data),
    sese_phi_substitution_returned_everywhere vertices (seseBlockPhiAssemblyBase data).snd
      data.snd.1.val.2 data.snd.1.property⟩

noncomputable def extractSeseBlockPhiAssembly (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h) : SeseBlockPhiAssembly V h :=
  ⟨(seseFixedHeaderBlockBaseAssembly vertices block).fst,
    (seseBlockPhiOuterPair vertices block,
      (splitSeseIndependentCells (seseFixedHeaderBlockBaseAssembly vertices block).snd).2)⟩

theorem sese_block_phi_extracted_base (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h) :
    seseBlockPhiAssemblyBase (extractSeseBlockPhiAssembly vertices block) =
      seseFixedHeaderBlockBaseAssembly vertices block := by
  let base := seseFixedHeaderBlockBaseAssembly vertices block
  change (⟨base.fst, joinSeseIndependentCells (splitSeseIndependentCells base.snd)⟩ : SeseNormalizedAssembly V h) = base
  rw [sese_independent_join_split]
  cases base
  rfl

theorem sese_block_phi_compile_extract (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h) :
    compileSeseBlockPhiAssembly vertices (extractSeseBlockPhiAssembly vertices block) = block := by
  apply Subtype.ext
  apply Prod.ext
  · change seseNormalizedRelation (seseBlockPhiAssemblyBase (extractSeseBlockPhiAssembly vertices block)) = block.val.1
    rw [sese_block_phi_extracted_base]
    exact sese_block_base_assembly_reconstruction vertices block
  · change ((seseBlockPhiAssemblyBase (extractSeseBlockPhiAssembly vertices block)).snd.val.2.1
      (sesePartitionLabel (seseBlockPhiAssemblyBase (extractSeseBlockPhiAssembly vertices block)).fst block.val.2)).val = block.val.2
    rw [sese_block_phi_extracted_base]
    exact (sese_block_normalized_exit vertices block).symm

theorem sese_block_phi_compiled_base (vertices : FiniteListing V) {h : V}
    (data : SeseBlockPhiAssembly V h) :
    seseFixedHeaderBlockBaseAssembly vertices (compileSeseBlockPhiAssembly vertices data) =
      seseBlockPhiAssemblyBase data :=
  sese_normalized_extract_compile vertices (seseBlockPhiAssemblyBase data)

theorem sese_block_phi_assembly_injective (vertices : FiniteListing V) {h : V}
    (first second : SeseBlockPhiAssembly V h)
    (equal : compileSeseBlockPhiAssembly vertices first = compileSeseBlockPhiAssembly vertices second) :
    first = second := by
  have bases := sese_normalized_assembly_injective vertices
    (seseBlockPhiAssemblyBase first) (seseBlockPhiAssemblyBase second)
    (congrArg (fun block => block.val.1) equal)
  have partitions := congrArg Sigma.fst bases
  obtain ⟨partition, a⟩ := first
  obtain ⟨otherPartition, b⟩ := second
  change partition = otherPartition at partitions
  cases partitions
  have baseCells : joinSeseIndependentCells (a.1.val.1, a.2) =
      joinSeseIndependentCells (b.1.val.1, b.2) :=
    eq_of_heq (Sigma.mk.inj bases).2
  have factors : (a.1.val.1, a.2) = (b.1.val.1, b.2) := by
    have projected := congrArg
      (fun cell : SeseNormalizedCellData partition => splitSeseIndependentCells cell) baseCells
    exact (sese_independent_split_join (partition := partition) (a.1.val.1, a.2)).symm.trans
      (projected.trans (sese_independent_split_join (partition := partition) (b.1.val.1, b.2)))
  have exits := congrArg (fun block => block.val.2) equal
  change ((joinSeseIndependentCells (a.1.val.1, a.2)).val.2.1 a.1.val.2).val =
    ((joinSeseIndependentCells (b.1.val.1, b.2)).val.2.1 b.1.val.2).val at exits
  have feeds : a.1.val.2 = b.1.val.2 :=
    ((joinSeseIndependentCells (a.1.val.1, a.2)).val.2.1 a.1.val.2).property.symm.trans
      ((congrArg (sesePartitionLabel partition) exits).trans
        ((joinSeseIndependentCells (b.1.val.1, b.2)).val.2.1 b.1.val.2).property)
  apply congrArg (fun cells : SeseBlockPhiCellData partition =>
    (⟨partition, cells⟩ : SeseBlockPhiAssembly V h))
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun factor : SeseIndependentCellFactors partition => factor.1) factors) feeds
  · exact congrArg (fun factor : SeseIndependentCellFactors partition => factor.2) factors

theorem sese_block_phi_extract_compile (vertices : FiniteListing V) {h : V}
    (data : SeseBlockPhiAssembly V h) :
    extractSeseBlockPhiAssembly vertices (compileSeseBlockPhiAssembly vertices data) = data := by
  apply sese_block_phi_assembly_injective vertices
  exact sese_block_phi_compile_extract vertices (compileSeseBlockPhiAssembly vertices data)

end ReducibleFlow.Formal

