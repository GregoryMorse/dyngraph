module
public import NumericCycleProfileRealization
public import FiniteLabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z t
variable {I : Type u} {J : Type w} {V : Type z} {W : Type t}

noncomputable def equalCycleInventoryFiberLabels (source : FiniteListing I) (target : FiniteListing J)
    (sourceSizes : I → Nat) (targetSizes : J → Nat)
    (same : CycleIndexLengthInventory source sourceSizes = CycleIndexLengthInventory target targetSizes) (length : Nat) :
    LabelIso (TagFiber sourceSizes length) (TagFiber targetSizes length) :=
  equalSizeLabelIso (tagFiberListing source sourceSizes length) (tagFiberListing target targetSizes length)
    ((cycle_index_inventory_length_fiber source sourceSizes length).trans
      ((congrFun same length).trans (cycle_index_inventory_length_fiber target targetSizes length).symm))

/-- Equal numeric multiplicities match cycles separately in every length fiber. -/
noncomputable def equalCycleInventoryIndexLabels (source : FiniteListing I) (target : FiniteListing J)
    (sourceSizes : I → Nat) (targetSizes : J → Nat)
    (same : CycleIndexLengthInventory source sourceSizes = CycleIndexLengthInventory target targetSizes) : LabelIso I J :=
  (tagFiberCoordinates sourceSizes).trans
    ((fiberwiseLabelIso (equalCycleInventoryFiberLabels source target sourceSizes targetSizes same)).trans
      (tagFiberCoordinates targetSizes).symm)

theorem equal_cycle_inventory_index_length (source : FiniteListing I) (target : FiniteListing J)
    (sourceSizes : I → Nat) (targetSizes : J → Nat)
    (same : CycleIndexLengthInventory source sourceSizes = CycleIndexLengthInventory target targetSizes) (i : I) :
    targetSizes ((equalCycleInventoryIndexLabels source target sourceSizes targetSizes same).forward i) = sourceSizes i :=
  ((equalCycleInventoryFiberLabels source target sourceSizes targetSizes same (sourceSizes i)).forward ⟨i, rfl⟩).property

def cycleAtlasTransportConjugacy (first : LabelIso V V) (second : LabelIso W W)
    (sourceSizes : I → Nat) (targetSizes : J → Nat)
    (sourcePositive : ∀ i, 0 < sourceSizes i) (targetPositive : ∀ j, 0 < targetSizes j)
    (sourceAtlas : PermutationCycleAtlas first sourceSizes sourcePositive)
    (targetAtlas : PermutationCycleAtlas second targetSizes targetPositive)
    (indices : LabelIso I J) (preserves : ∀ i, targetSizes (indices.forward i) = sourceSizes i) : LabelIso V W :=
  sourceAtlas.labels.trans ((cyclicAtlasLabelTransport sourceSizes targetSizes indices preserves).trans targetAtlas.labels.symm)

theorem cycle_atlas_transport_conjugacy_commutes (first : LabelIso V V) (second : LabelIso W W)
    (sourceSizes : I → Nat) (targetSizes : J → Nat)
    (sourcePositive : ∀ i, 0 < sourceSizes i) (targetPositive : ∀ j, 0 < targetSizes j)
    (sourceAtlas : PermutationCycleAtlas first sourceSizes sourcePositive)
    (targetAtlas : PermutationCycleAtlas second targetSizes targetPositive)
    (indices : LabelIso I J) (preserves : ∀ i, targetSizes (indices.forward i) = sourceSizes i) (v : V) :
    (cycleAtlasTransportConjugacy first second sourceSizes targetSizes sourcePositive targetPositive
      sourceAtlas targetAtlas indices preserves).forward (first.forward v) =
        second.forward ((cycleAtlasTransportConjugacy first second sourceSizes targetSizes sourcePositive targetPositive
          sourceAtlas targetAtlas indices preserves).forward v) := by
  let coordinates := cyclicAtlasLabelTransport sourceSizes targetSizes indices preserves
  exact (congrArg (fun point => targetAtlas.labels.backward (coordinates.forward point)) (sourceAtlas.commutes v)).trans
    ((congrArg targetAtlas.labels.backward
      (cyclic_atlas_label_transport_commutes sourceSizes targetSizes sourcePositive targetPositive indices preserves
        (sourceAtlas.labels.forward v))).trans
      (conjugate_backward_commutes targetAtlas.labels second (cyclicAtlasPermutation targetSizes targetPositive)
        targetAtlas.commutes (coordinates.forward (sourceAtlas.labels.forward v))))

/-- Any two finite permutations with the same actual numeric cycle inventory
are conjugate, even when their carrier types have different universes. -/
noncomputable def actualCycleInventoryConjugacy (source : FiniteListing V) (target : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W)
    (same : PermutationOrbitInventory source first = PermutationOrbitInventory target second) : LabelIso V W := by
  let sourceCycles := permutationOrbitListing source first
  let targetCycles := permutationOrbitListing target second
  let sourceSizes := finiteOrbitPeriod source first
  let targetSizes := finiteOrbitPeriod target second
  let sourcePositive := finite_orbit_period_positive source first
  let targetPositive := finite_orbit_period_positive target second
  let sourceAtlas := finitePermutationCycleAtlas source first
  let targetAtlas := finitePermutationCycleAtlas target second
  have cyclesSame : CycleIndexLengthInventory sourceCycles sourceSizes = CycleIndexLengthInventory targetCycles targetSizes :=
    (permutation_orbit_inventory_atlas source sourceCycles first sourceSizes sourcePositive sourceAtlas).symm.trans
      (same.trans (permutation_orbit_inventory_atlas target targetCycles second targetSizes targetPositive targetAtlas))
  exact cycleAtlasTransportConjugacy first second sourceSizes targetSizes sourcePositive targetPositive sourceAtlas targetAtlas
    (equalCycleInventoryIndexLabels sourceCycles targetCycles sourceSizes targetSizes cyclesSame)
    (equal_cycle_inventory_index_length sourceCycles targetCycles sourceSizes targetSizes cyclesSame)

theorem actual_cycle_inventory_conjugacy_commutes (source : FiniteListing V) (target : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W)
    (same : PermutationOrbitInventory source first = PermutationOrbitInventory target second) (v : V) :
    (actualCycleInventoryConjugacy source target first second same).forward (first.forward v) =
      second.forward ((actualCycleInventoryConjugacy source target first second same).forward v) := by
  unfold actualCycleInventoryConjugacy
  apply cycle_atlas_transport_conjugacy_commutes

end ReducibleFlow.Formal

