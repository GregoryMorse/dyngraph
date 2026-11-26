module
public import SeseNormalizedGraphExtraction

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem sese_normalized_extract_partition {h : V} (vertices : FiniteListing V)
    (data : SeseNormalizedAssembly V h) :
    (extractSeseNormalizedAssembly vertices h (compileSeseNormalizedAssembly vertices data)).fst = data.fst := by
  apply pointed_partition_ext
  have flat : Acyclic (deleteVertex data.snd.val.2.2.val (sesePartitionLabel data.fst h)) :=
    Eq.mpr (congrArg (fun root => Acyclic (deleteVertex data.snd.val.2.2.val root))
      (sese_partition_label_root data.fst)) data.snd.val.2.2.property.2.1
  exact sese_substitution_canonical_entry vertices.elements vertices.complete (sese_partition_entry_label data.fst)
    (fun q => (data.snd.val.2.1 q).property) (sese_partition_root_fiber data.fst) data.snd.property.2.2.1
    data.snd.val.2.2.property.1 data.snd.val.2.2.property.2.2.1 flat
    data.snd.val.2.2.property.2.2.2 data.snd.property.2.2.2

theorem sese_normalized_assembly_injective {h : V} (vertices : FiniteListing V)
    (first second : SeseNormalizedAssembly V h) (equal : seseNormalizedRelation first = seseNormalizedRelation second) :
    first = second := by
  have compiled : compileSeseNormalizedAssembly vertices first = compileSeseNormalizedAssembly vertices second := Subtype.ext equal
  have partitions := congrArg (fun graph => (extractSeseNormalizedAssembly vertices h graph).fst) compiled
  rw [sese_normalized_extract_partition, sese_normalized_extract_partition] at partitions
  obtain ⟨partition, a⟩ := first
  obtain ⟨otherPartition, b⟩ := second
  change partition = otherPartition at partitions
  cases partitions
  apply congrArg (fun payload : SeseNormalizedCellData partition => (⟨partition, payload⟩ : SeseNormalizedAssembly V h))
  apply Subtype.ext
  apply Prod.ext
  · funext x y
    apply propext
    constructor
    · intro edge
      have same := a.property.1 x y edge
      have original : seseNormalizedRelation ⟨partition, a⟩ x y := (sese_substitution_internal same).mpr edge
      have restored : seseNormalizedRelation ⟨partition, b⟩ x y :=
        Eq.mp (congrArg (fun relation => relation x y) equal) original
      exact (sese_substitution_internal same).mp restored
    · intro edge
      have same := b.property.1 x y edge
      have original : seseNormalizedRelation ⟨partition, b⟩ x y := (sese_substitution_internal same).mpr edge
      have restored : seseNormalizedRelation ⟨partition, a⟩ x y :=
        Eq.mpr (congrArg (fun relation => relation x y) equal) original
      exact (sese_substitution_internal same).mp restored
  · apply Prod.ext
    · funext q
      apply Subtype.ext
      by_cases root : q = sesePartitionLabel partition h
      · exact (sese_partition_root_fiber partition _ ((a.val.2.1 q).property.trans root)).trans
          (sese_partition_root_fiber partition _ ((b.val.2.1 q).property.trans root)).symm
      · have source : ExitSource (seseNormalizedRelation ⟨partition, a⟩)
            (fun x => sesePartitionLabel partition x = q) (a.val.2.1 q).val :=
          (sese_substitution_exit_source (sese_partition_entry_label partition)
            (fun q => (a.val.2.1 q).property) a.property.2.2.1 a.val.2.2.property.1 a.val.2.2.property.2.2.1 q root).1
        have restored : ExitSource (seseNormalizedRelation ⟨partition, b⟩)
            (fun x => sesePartitionLabel partition x = q) (a.val.2.1 q).val :=
          Eq.mp (congrArg (fun relation => ExitSource relation
            (fun x => sesePartitionLabel partition x = q) (a.val.2.1 q).val) equal) source
        exact (sese_substitution_exit_source (sese_partition_entry_label partition)
          (fun q => (b.val.2.1 q).property) b.property.2.2.1 b.val.2.2.property.1 b.val.2.2.property.2.2.1 q root).2
          _ restored
    · apply Subtype.ext
      have firstQuotient : quotientRelation (seseNormalizedRelation ⟨partition, a⟩) (sesePartitionLabel partition) = a.val.2.2.val :=
        sese_substitution_quotient (sese_partition_entry_label partition) (fun q => (a.val.2.1 q).property)
          a.val.2.2.property.2.2.1
      have secondQuotient : quotientRelation (seseNormalizedRelation ⟨partition, b⟩) (sesePartitionLabel partition) = b.val.2.2.val :=
        sese_substitution_quotient (sese_partition_entry_label partition) (fun q => (b.val.2.1 q).property)
          b.val.2.2.property.2.2.1
      exact firstQuotient.symm.trans ((congrArg (fun relation => quotientRelation relation (sesePartitionLabel partition)) equal).trans secondQuotient)

theorem sese_normalized_extract_compile {h : V} (vertices : FiniteListing V)
    (data : SeseNormalizedAssembly V h) :
    extractSeseNormalizedAssembly vertices h (compileSeseNormalizedAssembly vertices data) = data := by
  apply sese_normalized_assembly_injective vertices
  exact congrArg Subtype.val (sese_normalized_compile_extract vertices h (compileSeseNormalizedAssembly vertices data))

end ReducibleFlow.Formal

