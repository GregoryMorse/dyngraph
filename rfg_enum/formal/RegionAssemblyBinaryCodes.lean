module
public import PooledRegionAssemblies
public import InjectionCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

def regionEdgeCode {h : V} (partition : PointedPartition V h) (regions : PartitionRegions partition) : V → V → Prop :=
  fun a b => ∃ (c : PartitionRoot partition) (x y : PartitionFiber partition c),
    x.val = a ∧ y.val = b ∧ (regions c).val x y

theorem region_edge_code_on_fiber {h : V} (partition : PointedPartition V h)
    (regions : PartitionRegions partition) (c : PartitionRoot partition) (x y : PartitionFiber partition c) :
    regionEdgeCode partition regions x.val y.val ↔ (regions c).val x y := by
  constructor
  · rintro ⟨d, a, b, sameA, sameB, edge⟩
    have sameOwner : partition.owner x.val = d.val := (congrArg partition.owner sameA).symm.trans a.property
    have same : d = c := partition_roots_unique partition d c x.val sameOwner x.property
    subst d
    have ax : a = x := Subtype.ext sameA
    have sameSecond : b = y := Subtype.ext sameB
    subst a
    subst b
    exact edge
  · exact fun edge => ⟨c, x, y, rfl, rfl, edge⟩

theorem region_edge_code_injective {h : V} (partition : PointedPartition V h)
    (first second : PartitionRegions partition)
    (same : regionEdgeCode partition first = regionEdgeCode partition second) : first = second := by
  funext c
  apply Subtype.ext
  funext x y
  apply propext
  have exposed := region_edge_code_on_fiber partition first c x y
  rw [same] at exposed
  exact exposed.symm.trans (region_edge_code_on_fiber partition second c x y)

def partitionHeaderEdgeCode {h : V} (partition : PointedPartition V h)
    (edges : {v : V // v ≠ h} → PartitionRoot partition → Prop) : V → V → Prop :=
  fun a b => ∃ (x : {v : V // v ≠ h}) (c : PartitionRoot partition), x.val = a ∧ c.val = b ∧ edges x c

theorem partition_header_edge_code_on_labels {h : V} (partition : PointedPartition V h)
    (edges : {v : V // v ≠ h} → PartitionRoot partition → Prop)
    (x : {v : V // v ≠ h}) (c : PartitionRoot partition) :
    partitionHeaderEdgeCode partition edges x.val c.val ↔ edges x c := by
  constructor
  · rintro ⟨y, d, sameY, sameD, edge⟩
    have yx : y = x := Subtype.ext sameY
    have dc : d = c := Subtype.ext sameD
    subst y
    subst d
    exact edge
  · exact fun edge => ⟨x, c, rfl, rfl, edge⟩

theorem partition_header_edge_code_injective {h : V} (partition : PointedPartition V h)
    (first second : {v : V // v ≠ h} → PartitionRoot partition → Prop)
    (same : partitionHeaderEdgeCode partition first = partitionHeaderEdgeCode partition second) : first = second := by
  funext x c
  apply propext
  have exposed := partition_header_edge_code_on_labels partition first x c
  rw [same] at exposed
  exact exposed.symm.trans (partition_header_edge_code_on_labels partition second x c)

def partitionFeederCode {h : V} (partition : PointedPartition V h)
    (feeds : P → PartitionRoot partition → Prop) : P → V → Prop :=
  fun pool v => ∃ c : PartitionRoot partition, c.val = v ∧ feeds pool c

theorem partition_feeder_code_on_head {h : V} (partition : PointedPartition V h)
    (feeds : P → PartitionRoot partition → Prop) (pool : P) (c : PartitionRoot partition) :
    partitionFeederCode partition feeds pool c.val ↔ feeds pool c := by
  constructor
  · rintro ⟨d, sameD, feed⟩
    have dc : d = c := Subtype.ext sameD
    subst d
    exact feed
  · exact fun feed => ⟨c, rfl, feed⟩

theorem partition_feeder_code_injective {h : V} (partition : PointedPartition V h)
    (first second : P → PartitionRoot partition → Prop)
    (same : partitionFeederCode partition first = partitionFeederCode partition second) : first = second := by
  funext pool c
  apply propext
  have exposed := partition_feeder_code_on_head partition first pool c
  rw [same] at exposed
  exact exposed.symm.trans (partition_feeder_code_on_head partition second pool c)

def pointedOwnerEdgeCode {h : V} (partition : PointedPartition V h) : V → V → Prop :=
  fun a b => partition.owner a = b

theorem pointed_owner_edge_code_injective {h : V} (first second : PointedPartition V h)
    (same : pointedOwnerEdgeCode first = pointedOwnerEdgeCode second) : first = second := by
  apply pointed_partition_ext
  funext a
  have owns : pointedOwnerEdgeCode first a (first.owner a) := rfl
  rw [same] at owns
  exact owns.symm

end ReducibleFlow.Formal

