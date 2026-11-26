module
public import PointedComplementPartitionInverse

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantRootedPartitionMap (permutation : LabelIso V V) :=
  {partition : RootedPartitionMap V //
    ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v)}

theorem pointed_complement_rooted_commutes_iff {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : PointedPartition V h) :
    (∀ v, (pointedComplementRootedMap partition).owner
      ((fixedRootComplementPermutation permutation h fixed).forward v) =
        (fixedRootComplementPermutation permutation h fixed).forward
          ((pointedComplementRootedMap partition).owner v)) ↔
    (∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v)) := by
  constructor
  · intro commutes v
    by_cases same : v = h
    · subst v
      rw [fixed, partition.root, fixed]
    · exact congrArg Subtype.val (commutes ⟨v, same⟩)
  · intro commutes v
    exact Subtype.ext (commutes v.val)

noncomputable def equivariantPointedComplementRootedMapLabels {h : V}
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    LabelIso (EquivariantPointedPartition permutation h)
      (EquivariantRootedPartitionMap (fixedRootComplementPermutation permutation h fixed)) :=
  markedSubtypeLabels (pointedComplementRootedMapLabels h) _ _
    (pointed_complement_rooted_commutes_iff permutation fixed)

def equivariantRootedMapSetPartition {permutation : LabelIso V V}
    (partition : EquivariantRootedPartitionMap permutation) : EquivariantSetPartition permutation :=
  ⟨rootedMapSetoid partition.val, fun a b =>
    ⟨fun same => (partition.property a).trans ((congrArg permutation.forward same).trans (partition.property b).symm),
      fun same => label_iso_injective permutation
        ((partition.property a).symm.trans (same.trans (partition.property b)))⟩⟩

end ReducibleFlow.Formal

