module
public import SesePartitionAtoms
public import MomentEndpoints

@[expose] public section

/-! Normalized independent data: one pointed partition, internal edges
confined to its cells, one exit per cell, and a flat outer graph. The
constituent conditions are literal SESE-block conditions; the assembled
graph's correctness is derived. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def SeseNormalizedCellData {h : V} (partition : PointedPartition V h) :=
  {payload : (V → V → Prop) × ((∀ q : SesePartitionAtom partition, {x // sesePartitionLabel partition x = q}) ×
      ValidFlatGraph (SesePartitionAtom partition) (sesePartitionRoot partition)) //
    (∀ a b, payload.1 a b → sesePartitionLabel partition a = sesePartitionLabel partition b) ∧
    (∀ x, ¬ payload.1 x x) ∧ StrongFibers payload.1 (sesePartitionLabel partition) ∧
    (∀ q, q ≠ sesePartitionLabel partition h → ∀ root,
      T1T2Collapse (attachReturn (inducedRelation payload.1 (fun x => sesePartitionLabel partition x = q))
        (payload.2.1 q)
        ⟨q.val, sese_partition_entry_label partition q⟩) root)}

def SeseNormalizedAssembly (V : Type u) (h : V) :=
  Sigma (fun partition : PointedPartition V h => SeseNormalizedCellData partition)

def seseNormalizedRelation {h : V} (data : SeseNormalizedAssembly V h) : V → V → Prop :=
  seseSubstitutionRelation data.snd.val.1 (sesePartitionLabel data.fst) Subtype.val
    (fun q => (data.snd.val.2.1 q).val) data.snd.val.2.2.val

theorem sese_normalized_relation_strong {h : V} (data : SeseNormalizedAssembly V h) :
    Strong (seseNormalizedRelation data) :=
  sese_substitution_strong (sese_partition_entry_label data.fst)
    (fun q => (data.snd.val.2.1 q).property) data.snd.property.2.2.1
    data.snd.val.2.2.property.1 data.snd.val.2.2.property.2.2.1

theorem sese_normalized_relation_loopless {h : V} (data : SeseNormalizedAssembly V h) :
    ∀ x, ¬ seseNormalizedRelation data x x :=
  sese_substitution_loopless data.snd.property.2.1

theorem sese_normalized_relation_everywhere {h : V} (vertices : FiniteListing V)
    (data : SeseNormalizedAssembly V h) : ∀ root, T1T2Collapse (seseNormalizedRelation data) root := by
  have flat : Acyclic (deleteVertex data.snd.val.2.2.val (sesePartitionLabel data.fst h)) := by
    exact Eq.mpr (congrArg (fun root : SesePartitionAtom data.fst => Acyclic (deleteVertex data.snd.val.2.2.val root))
      (sese_partition_label_root data.fst)) data.snd.val.2.2.property.2.1
  exact sese_substitution_everywhere vertices.elements vertices.complete (sese_partition_entry_label data.fst)
    (fun q => (data.snd.val.2.1 q).property) (sese_partition_root_fiber data.fst) data.snd.property.2.2.1
    data.snd.val.2.2.property.1 data.snd.val.2.2.property.2.2.1 flat
    data.snd.val.2.2.property.2.2.2 data.snd.property.2.2.2

noncomputable def compileSeseNormalizedAssembly {h : V} (vertices : FiniteListing V)
    (data : SeseNormalizedAssembly V h) : RootSubsetGraph V (fun _ => True) :=
  ⟨seseNormalizedRelation data, sese_normalized_relation_strong data,
    sese_normalized_relation_loopless data, fun root _ => sese_normalized_relation_everywhere vertices data root⟩

end ReducibleFlow.Formal

