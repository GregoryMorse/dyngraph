module
public import SeseNormalizedAssemblyInjectivity
public import SigmaCounting

@[expose] public section

/-! Complete independent listings and cardinality transfer for every
original graph and every normalized SESE assembly. These listings establish
finiteness; the efficient block-series evaluator remains a separate task. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def seseNormalizedGraphLabels (vertices : FiniteListing V) (h : V) :
    LabelIso (RootSubsetGraph V (fun _ => True)) (SeseNormalizedAssembly V h) where
  forward := extractSeseNormalizedAssembly vertices h
  backward := compileSeseNormalizedAssembly vertices
  left_inverse := sese_normalized_compile_extract vertices h
  right_inverse := sese_normalized_extract_compile vertices

noncomputable def sesePartitionAtomListing (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) : FiniteListing (SesePartitionAtom partition) :=
  subtypeListing vertices _

noncomputable def seseNormalizedExitListing (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) :
    FiniteListing (∀ q : SesePartitionAtom partition, {x // sesePartitionLabel partition x = q}) :=
  piListing (sesePartitionAtomListing vertices partition)
    (fun q => subtypeListing vertices (fun x => sesePartitionLabel partition x = q))
    (fun q => ⟨q.val, sese_partition_entry_label partition q⟩)

noncomputable def seseNormalizedCellListing (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) : FiniteListing (SeseNormalizedCellData partition) :=
  subtypeListing (productListing (relationListing vertices.elements vertices.complete)
    (productListing (seseNormalizedExitListing vertices partition)
      (validFlatGraphListing (sesePartitionAtomListing vertices partition) (sesePartitionRoot partition)))) _

noncomputable def seseNormalizedAssemblyListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (SeseNormalizedAssembly V h) :=
  sigmaListing (pointedPartitionListing vertices h) (seseNormalizedCellListing vertices)

theorem sese_normalized_original_family_count (vertices : FiniteListing V) (h : V) :
    RootSubsetNumber vertices (fun _ => True) =
      finiteCardinality ⟨seseNormalizedAssemblyListing vertices h⟩ :=
  cardinality_bijection _ _ (extractSeseNormalizedAssembly vertices h) (compileSeseNormalizedAssembly vertices)
    (sese_normalized_compile_extract vertices h) (sese_normalized_extract_compile vertices)

theorem sese_normalized_original_partition_sum (vertices : FiniteListing V) (h : V) :
    RootSubsetNumber vertices (fun _ => True) =
      ((pointedPartitionListing vertices h).elements.map (fun partition =>
        finiteCardinality ⟨seseNormalizedCellListing vertices partition⟩)).sum :=
  (sese_normalized_original_family_count vertices h).trans
    (cardinality_sigma (pointedPartitionListing vertices h)
      (fun partition => ⟨seseNormalizedCellListing vertices partition⟩) ⟨seseNormalizedAssemblyListing vertices h⟩)

theorem sese_normalized_numeric_original_family_count (n : Nat) :
    EverywhereStrongNumber (n + 1) =
      finiteCardinality ⟨seseNormalizedAssemblyListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩ :=
  sese_normalized_original_family_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩

end ReducibleFlow.Formal

