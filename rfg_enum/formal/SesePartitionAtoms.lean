module
public import SeseBlockStructures

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev SesePartitionAtom {h : V} (partition : PointedPartition V h) :=
  {root : V // partition.owner root = root}

def sesePartitionLabel {h : V} (partition : PointedPartition V h) (x : V) : SesePartitionAtom partition :=
  ⟨partition.owner x, partition.idempotent x⟩

def sesePartitionRoot {h : V} (partition : PointedPartition V h) : SesePartitionAtom partition :=
  ⟨h, partition.root⟩

theorem sese_partition_entry_label {h : V} (partition : PointedPartition V h) (q : SesePartitionAtom partition) :
    sesePartitionLabel partition q.val = q := Subtype.ext q.property

theorem sese_partition_label_root {h : V} (partition : PointedPartition V h) :
    sesePartitionLabel partition h = sesePartitionRoot partition := Subtype.ext partition.root

theorem sese_partition_root_fiber {h : V} (partition : PointedPartition V h) :
    ∀ x, sesePartitionLabel partition x = sesePartitionLabel partition h → x = h := by
  intro x equal
  by_cases root : x = h
  · exact root
  · exact False.elim (partition.noRoot x root ((congrArg Subtype.val equal).trans partition.root))

theorem sese_canonical_partition_component_iff {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) (a b : V) :
    componentOf (deleteVertex E h) a = componentOf (deleteVertex E h) b ↔
      sesePartitionLabel (everywhereRootSesePartition h vertices complete strong everywhere) a =
        sesePartitionLabel (everywhereRootSesePartition h vertices complete strong everywhere) b :=
  component_eq_iff.trans ((everywhere_root_sese_partition_scc h vertices complete strong everywhere a b).trans
    ⟨fun same => Subtype.ext same, fun same => congrArg Subtype.val same⟩)

theorem sese_canonical_partition_deleted_block {E : V → V → Prop} (h : V)
    (vertices : List V) (complete : ∀ x, x ∈ vertices)
    (strong : Strong E) (everywhere : ∀ root, T1T2Collapse E root) (t : V) (different : t ≠ h) :
    DeletedSCC E h t = (fun x =>
      sesePartitionLabel (everywhereRootSesePartition h vertices complete strong everywhere) x =
        sesePartitionLabel (everywhereRootSesePartition h vertices complete strong everywhere) t) := by
  funext x
  apply propext
  exact (deleted_class_iff_component different).trans
    ((sese_canonical_partition_component_iff h vertices complete strong everywhere t x).trans eq_comm)

end ReducibleFlow.Formal

