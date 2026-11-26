module
public import SourcePoolAssemblyRelation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def sourcePoolAssemblyLabel {h : V} (partition : PointedPartition V h) (v : V) :
    Sum (PartitionRoot partition) Unit :=
  if different : v ≠ h then .inl (partitionBlock partition v different) else .inr ()

def sourcePoolAssemblyHeader {h : V} (partition : PointedPartition V h) : Sum (PartitionRoot partition) Unit → V
  | .inl c => c.val
  | .inr _ => h

theorem source_pool_assembly_label_root {h : V} (partition : PointedPartition V h) :
    sourcePoolAssemblyLabel partition h = .inr () := by
  unfold sourcePoolAssemblyLabel
  rw [dif_neg (fun different => different rfl)]

theorem source_pool_assembly_label_inl_iff {h : V} (partition : PointedPartition V h) (v : V)
    (c : PartitionRoot partition) :
    sourcePoolAssemblyLabel partition v = .inl c ↔ partition.owner v = c.val := by
  classical
  by_cases different : v ≠ h
  · rw [sourcePoolAssemblyLabel, dif_pos different]
    exact ⟨fun same => congrArg Subtype.val (Sum.inl.inj same),
      fun same => congrArg Sum.inl (Subtype.ext same)⟩
  · have same : v = h := Classical.not_not.mp different
    subst v
    rw [source_pool_assembly_label_root, partition.root]
    constructor
    · intro impossible
      cases impossible
    · intro impossible
      exact False.elim (c.property.1 impossible.symm)

theorem source_pool_assembly_label_inr_iff {h : V} (partition : PointedPartition V h) (v : V) :
    sourcePoolAssemblyLabel partition v = .inr () ↔ v = h := by
  classical
  by_cases different : v ≠ h
  · rw [sourcePoolAssemblyLabel, dif_pos different]
    constructor
    · intro impossible
      cases impossible
    · intro impossible
      exact False.elim (different impossible)
  · have same : v = h := Classical.not_not.mp different
    subst v
    rw [source_pool_assembly_label_root]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem source_pool_assembly_header_in {h : V} (partition : PointedPartition V h)
    (c : Sum (PartitionRoot partition) Unit) :
    sourcePoolAssemblyLabel partition (sourcePoolAssemblyHeader partition c) = c := by
  cases c with
  | inl c => exact (source_pool_assembly_label_inl_iff partition c.val c).mpr c.property.2
  | inr tag => cases tag; exact source_pool_assembly_label_root partition

theorem source_pool_assembly_header_label {h : V} (partition : PointedPartition V h) (v : V) :
    sourcePoolAssemblyHeader partition (sourcePoolAssemblyLabel partition v) = partition.owner v := by
  classical
  by_cases different : v ≠ h
  · rw [sourcePoolAssemblyLabel, dif_pos different]
    rfl
  · have same : v = h := Classical.not_not.mp different
    subst v
    rw [source_pool_assembly_label_root, partition.root]
    rfl

theorem source_pool_assembly_labels_equal_iff {h : V} (partition : PointedPartition V h) (a b : V) :
    sourcePoolAssemblyLabel partition a = sourcePoolAssemblyLabel partition b ↔ partition.owner a = partition.owner b := by
  constructor
  · intro same
    have headers := congrArg (sourcePoolAssemblyHeader partition) same
    simpa only [source_pool_assembly_header_label] using headers
  · intro same
    by_cases different : a ≠ h
    · let c := partitionBlock partition a different
      have left := (source_pool_assembly_label_inl_iff partition a c).mpr rfl
      have right := (source_pool_assembly_label_inl_iff partition b c).mpr same.symm
      exact left.trans right.symm
    · have root : a = h := Classical.not_not.mp different
      subst a
      have second : b = h := by
        by_cases root : b = h
        · exact root
        · exact False.elim (partition.noRoot b root (same.symm.trans partition.root))
      subst b
      rfl

theorem source_pool_assembly_cross_targets_header {h : V} (partition : PointedPartition V h)
    (regions : PartitionRegions partition) (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    {a b : V} (edge : sourcePoolAssemblyRelation partition regions graph a b)
    (different : sourcePoolAssemblyLabel partition a ≠ sourcePoolAssemblyLabel partition b) :
    b = sourcePoolAssemblyHeader partition (sourcePoolAssemblyLabel partition b) := by
  rw [source_pool_assembly_header_label]
  rcases edge with ⟨_, c, _, same⟩ | ⟨c, first, second, left, right, _⟩ | ⟨tail, c, _, same, _⟩
  · exact same.trans ((congrArg partition.owner same).trans c.property.2).symm
  · have owners : partition.owner a = partition.owner b :=
      (congrArg partition.owner left).trans (first.property.trans
        (second.property.symm.trans (congrArg partition.owner right).symm))
    exact False.elim (different ((source_pool_assembly_labels_equal_iff partition a b).mpr owners))
  · exact same.trans ((congrArg partition.owner same).trans c.property.2).symm

end ReducibleFlow.Formal

