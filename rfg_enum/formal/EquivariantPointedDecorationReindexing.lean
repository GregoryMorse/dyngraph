module
public import EquivariantPartitionRootChoices
public import EquivariantComplementRegionInverse

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {I : Type u} {J : Type w} {V : Type u}

def dependentSigmaReindexLabels (labels : LabelIso I J) (fiber : J → Type z) :
    LabelIso (Sigma (fun i => fiber (labels.forward i))) (Sigma fiber) where
  forward data := ⟨labels.forward data.fst, data.snd⟩
  backward data := ⟨labels.backward data.fst, (labels.right_inverse data.fst).symm ▸ data.snd⟩
  left_inverse := by
    intro ⟨i, data⟩
    exact Sigma.ext (labels.left_inverse i) (eqRec_heq (labels.right_inverse (labels.forward i)).symm data)
  right_inverse := by
    intro ⟨j, data⟩
    exact Sigma.ext (labels.right_inverse j) (eqRec_heq (labels.right_inverse j).symm data)

def sigmaFiberwiseLabels {A : Type u} (first second : A → Type z)
    (labels : ∀ a, LabelIso (first a) (second a)) : LabelIso (Sigma first) (Sigma second) where
  forward data := ⟨data.fst, (labels data.fst).forward data.snd⟩
  backward data := ⟨data.fst, (labels data.fst).backward data.snd⟩
  left_inverse := by
    intro ⟨a, data⟩
    exact Sigma.ext rfl (heq_of_eq ((labels a).left_inverse data))
  right_inverse := by
    intro ⟨a, data⟩
    exact Sigma.ext rfl (heq_of_eq ((labels a).right_inverse data))

abbrev EquivariantDecoratedRootSystemFiber (vertices : FiniteListing V)
    {permutation : LabelIso V V} (system : EquivariantPartitionRootSystems permutation) :=
  {regions : EquivariantPartitionRegionFamily vertices system.fst //
    ∀ block, (regions.val block).fst = system.snd.val block}

abbrev EquivariantDecoratedRootSystems (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (fun system : EquivariantPartitionRootSystems permutation => EquivariantDecoratedRootSystemFiber vertices system)

def equivariantDecoratedRootSystemLabels (vertices : FiniteListing V) (permutation : LabelIso V V) :
    LabelIso (EquivariantDecoratedRootSystems vertices permutation) (EquivariantDecoratedPartition vertices permutation) where
  forward data := ⟨data.fst.fst, data.snd.val⟩
  backward data := ⟨⟨data.fst, equivariantPartitionRegionHeaders vertices data.fst data.snd⟩, ⟨data.snd, fun _ => rfl⟩⟩
  left_inverse := by
    intro ⟨⟨partition, ⟨system, commutes⟩⟩, ⟨regions, headers⟩⟩
    let predicate := fun (system : EquivariantPartitionRootSystem partition)
      (regions : EquivariantPartitionRegionFamily vertices partition) =>
        ∀ block, (regions.val block).fst = system.val block
    have same : equivariantPartitionRegionHeaders vertices partition regions =
        (⟨system, commutes⟩ : EquivariantPartitionRootSystem partition) :=
      Subtype.ext (funext headers)
    have inner := sigma_subtype_components_ext predicate
      (first := ⟨equivariantPartitionRegionHeaders vertices partition regions, ⟨regions, fun _ => rfl⟩⟩)
      (second := ⟨⟨system, commutes⟩, ⟨regions, headers⟩⟩) same rfl
    exact congrArg (fun data : Sigma (fun system => {regions // predicate system regions}) =>
      (⟨⟨partition, data.fst⟩, data.snd⟩ : EquivariantDecoratedRootSystems vertices permutation)) inner
  right_inverse := by
    intro ⟨partition, regions⟩
    rfl

theorem equivariant_pointed_root_system_header {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (block : Quotient (pointedComplementSetoid partition.val)) :
    ((equivariantPointedComplementRootSystemLabels permutation fixed).forward partition).snd.val block =
      pointedQuotientBlockHeader partition.val block := by
  apply Subtype.ext
  apply Subtype.ext
  induction block using Quotient.inductionOn with
  | h v => rfl

noncomputable def equivariantPointedDecorationFiberLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h) :
    LabelIso (EquivariantPointedPartitionRegions permutation fixed partition)
      (EquivariantDecoratedRootSystemFiber (subtypeListing vertices (fun v => v ≠ h))
        ((equivariantPointedComplementRootSystemLabels permutation fixed).forward partition)) :=
  (equivariantPointedComplementRegionLabels vertices permutation fixed partition).trans
    (markedSubtypeLabels
      (LabelIso.identity (EquivariantPartitionRegionFamily (subtypeListing vertices (fun v => v ≠ h))
        (equivariantPointedComplementPartition permutation fixed partition))) _ _
      (fun _regions =>
        ⟨fun headers block => (headers block).trans (equivariant_pointed_root_system_header permutation fixed partition block),
          fun headers block => (headers block).trans (equivariant_pointed_root_system_header permutation fixed partition block).symm⟩))

abbrev EquivariantPointedPartitionDecorations (permutation : LabelIso V V) (h : V)
    (fixed : permutation.forward h = h) :=
  Sigma (fun partition : EquivariantPointedPartition permutation h =>
    EquivariantPointedPartitionRegions permutation fixed partition)

noncomputable def equivariantPointedDecorationLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    LabelIso (EquivariantPointedPartitionDecorations permutation h fixed)
      (EquivariantDecoratedPartition (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)) :=
  (sigmaFiberwiseLabels _ _ (equivariantPointedDecorationFiberLabels vertices permutation fixed)).trans
    ((dependentSigmaReindexLabels (equivariantPointedComplementRootSystemLabels permutation fixed)
      (EquivariantDecoratedRootSystemFiber (subtypeListing vertices (fun v => v ≠ h)))).trans
      (equivariantDecoratedRootSystemLabels (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)))

end ReducibleFlow.Formal

