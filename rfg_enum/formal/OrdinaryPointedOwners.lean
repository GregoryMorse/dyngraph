module
public import PartitionRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem option_partition_owner_exists (partition : PointedPartition (Option V) none) (v : V) :
    ∃ owner : V, partition.owner (some v) = some owner := by
  cases value : partition.owner (some v) with
  | none => exact False.elim (partition.noRoot (some v) (by simp) value)
  | some owner => exact ⟨owner, rfl⟩

noncomputable def ordinaryPointedOwner (partition : PointedPartition (Option V) none) (v : V) : V :=
  Classical.choose (option_partition_owner_exists partition v)

theorem ordinary_pointed_owner_some (partition : PointedPartition (Option V) none) (v : V) :
    partition.owner (some v) = some (ordinaryPointedOwner partition v) :=
  Classical.choose_spec (option_partition_owner_exists partition v)

theorem ordinary_pointed_owner_idempotent (partition : PointedPartition (Option V) none) (v : V) :
    ordinaryPointedOwner partition (ordinaryPointedOwner partition v) = ordinaryPointedOwner partition v := by
  have same := partition.idempotent (some v)
  rw [ordinary_pointed_owner_some partition v, ordinary_pointed_owner_some] at same
  exact Option.some.inj same

def liftOrdinaryPointedOwner (owner : V → V) (idempotent : ∀ v, owner (owner v) = owner v) :
    PointedPartition (Option V) none where
  owner := Option.map owner
  root := rfl
  noRoot := by
    intro v different same
    cases v with
    | none => exact different rfl
    | some v => cases same
  idempotent := by
    intro v
    cases v with
    | none => rfl
    | some v => exact congrArg some (idempotent v)

theorem ordinary_pointed_owner_lift (owner : V → V) (idempotent : ∀ v, owner (owner v) = owner v)
    (v : V) : ordinaryPointedOwner (liftOrdinaryPointedOwner owner idempotent) v = owner v := by
  have someEq := ordinary_pointed_owner_some (liftOrdinaryPointedOwner owner idempotent) v
  exact (Option.some.inj someEq).symm

theorem lift_ordinary_pointed_owner (partition : PointedPartition (Option V) none) :
    liftOrdinaryPointedOwner (ordinaryPointedOwner partition) (ordinary_pointed_owner_idempotent partition) =
      partition := by
  apply pointed_partition_ext
  funext v
  cases v with
  | none => exact partition.root.symm
  | some v => exact (ordinary_pointed_owner_some partition v).symm

theorem ordinary_pointed_owner_ext (first second : PointedPartition (Option V) none)
    (same : ∀ v, ordinaryPointedOwner first v = ordinaryPointedOwner second v) : first = second := by
  apply pointed_partition_ext
  funext v
  cases v with
  | none => exact first.root.trans second.root.symm
  | some v => rw [ordinary_pointed_owner_some, ordinary_pointed_owner_some, same v]

end ReducibleFlow.Formal

