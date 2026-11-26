module
public import EquivariantComplementPartitionInverse
public import EquivariantPartitionRegionFamilies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantUnrootedChoice (permutation : LabelIso V V) :=
  {choices : UnrootedRootedChoices V //
    ∀ v, choices.snd.val (permutation.forward v) = permutation.forward (choices.snd.val v)}

def equivariantRootedMapChoiceLabels (permutation : LabelIso V V) :
    LabelIso (EquivariantRootedPartitionMap permutation) (EquivariantUnrootedChoice permutation) :=
  markedSubtypeLabels (unrootedRootedMapLabels V) _ _ (fun _ => Iff.rfl)

abbrev EquivariantPartitionChosenRoots {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) :=
  {roots : UnrootedPartitionRoots partition.val //
    ∀ v, roots.val (permutation.forward v) = permutation.forward (roots.val v)}

def equivariantChoicePartition {permutation : LabelIso V V}
    (choices : EquivariantUnrootedChoice permutation) : EquivariantSetPartition permutation :=
  ⟨choices.val.fst, fun a b => by
    rw [← unrooted_chosen_roots_same_class choices.val.fst choices.val.snd a b,
      ← unrooted_chosen_roots_same_class choices.val.fst choices.val.snd
        (permutation.forward a) (permutation.forward b), choices.property a, choices.property b]
    exact ⟨congrArg permutation.forward, label_iso_injective permutation⟩⟩

abbrev EquivariantPartitionRootChoices (permutation : LabelIso V V) :=
  Sigma (fun partition : EquivariantSetPartition permutation => EquivariantPartitionChosenRoots partition)

def equivariantUnrootedChoicePartitionLabels (permutation : LabelIso V V) :
    LabelIso (EquivariantUnrootedChoice permutation) (EquivariantPartitionRootChoices permutation) where
  forward choices := ⟨equivariantChoicePartition choices, ⟨choices.val.snd, choices.property⟩⟩
  backward choices := ⟨⟨choices.fst.val, choices.snd.val⟩, choices.snd.property⟩
  left_inverse choices := Subtype.ext rfl
  right_inverse := by
    intro ⟨⟨partition, invariant⟩, roots⟩
    rfl

def equivariantRootedMapRootChoiceLabels (permutation : LabelIso V V) :
    LabelIso (EquivariantRootedPartitionMap permutation) (EquivariantPartitionRootChoices permutation) :=
  (equivariantRootedMapChoiceLabels permutation).trans (equivariantUnrootedChoicePartitionLabels permutation)

abbrev EquivariantPartitionRootSystem {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) :=
  {system : PartitionRootSystem partition.val // ∀ block,
    permutation.forward (system block).val =
      (system ((equivariantPartitionBlockPermutation partition).forward block)).val}

theorem equivariant_roots_block_system_commutes_iff {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (roots : UnrootedPartitionRoots partition.val) :
    (∀ block, permutation.forward (rootsToBlockSystem partition.val roots block).val =
      (rootsToBlockSystem partition.val roots ((equivariantPartitionBlockPermutation partition).forward block)).val) ↔
    (∀ v, roots.val (permutation.forward v) = permutation.forward (roots.val v)) := by
  constructor
  · intro commutes v
    exact (commutes (Quotient.mk partition.val v)).symm
  · intro commutes block
    induction block using Quotient.inductionOn with
    | h v => exact (commutes v).symm

def equivariantPartitionRootSystemLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) :
    LabelIso (EquivariantPartitionChosenRoots partition) (EquivariantPartitionRootSystem partition) :=
  markedSubtypeLabels (partitionRootSystemLabels partition.val) _ _
    (equivariant_roots_block_system_commutes_iff partition)

abbrev EquivariantPartitionRootSystems (permutation : LabelIso V V) :=
  Sigma (fun partition : EquivariantSetPartition permutation => EquivariantPartitionRootSystem partition)

def equivariantPartitionRootChoicesSystemLabels (permutation : LabelIso V V) :
    LabelIso (EquivariantPartitionRootChoices permutation) (EquivariantPartitionRootSystems permutation) where
  forward choices := ⟨choices.fst, (equivariantPartitionRootSystemLabels choices.fst).forward choices.snd⟩
  backward systems := ⟨systems.fst, (equivariantPartitionRootSystemLabels systems.fst).backward systems.snd⟩
  left_inverse := by
    intro ⟨partition, roots⟩
    change Sigma.mk partition
      ((equivariantPartitionRootSystemLabels partition).backward
        ((equivariantPartitionRootSystemLabels partition).forward roots)) = Sigma.mk partition roots
    rw [(equivariantPartitionRootSystemLabels partition).left_inverse roots]
  right_inverse := by
    intro ⟨partition, system⟩
    change Sigma.mk partition
      ((equivariantPartitionRootSystemLabels partition).forward
        ((equivariantPartitionRootSystemLabels partition).backward system)) = Sigma.mk partition system
    rw [(equivariantPartitionRootSystemLabels partition).right_inverse system]

def equivariantRootedMapRootSystemLabels (permutation : LabelIso V V) :
    LabelIso (EquivariantRootedPartitionMap permutation) (EquivariantPartitionRootSystems permutation) :=
  (equivariantRootedMapRootChoiceLabels permutation).trans (equivariantPartitionRootChoicesSystemLabels permutation)

noncomputable def equivariantPointedComplementRootSystemLabels {h : V}
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    LabelIso (EquivariantPointedPartition permutation h)
      (EquivariantPartitionRootSystems (fixedRootComplementPermutation permutation h fixed)) :=
  (equivariantPointedComplementRootedMapLabels permutation fixed).trans
    (equivariantRootedMapRootSystemLabels (fixedRootComplementPermutation permutation h fixed))

def equivariantPartitionRegionHeaders (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation)
    (regions : EquivariantPartitionRegionFamily vertices partition) : EquivariantPartitionRootSystem partition :=
  ⟨fun block => (regions.val block).fst, fun block =>
    congrArg (fun region : PointedRegion
      (PartitionBlock partition.val ((equivariantPartitionBlockPermutation partition).forward block)) => region.fst.val)
      (regions.property block)⟩

end ReducibleFlow.Formal

