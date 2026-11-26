module
public import MarkedPermutationRestriction
public import GraphInventoryProfileBurnside

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {W : Type w} {A : Type z}

def finiteTagImageRawFiberLabels (tag : V → A) (image : FiniteTagImage tag) :
    LabelIso (TagFiber (finiteTagImageTag tag) image) (TagFiber tag image.val) where
  forward value := ⟨value.val, congrArg Subtype.val value.property⟩
  backward value := ⟨value.val, Subtype.ext value.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

def tagFiberRelabelLabels (first : V → A) (second : W → A) (labels : LabelIso V W)
    (compatible : ∀ value, second (labels.forward value) = first value) (tag : A) :
    LabelIso (TagFiber first tag) (TagFiber second tag) where
  forward value := ⟨labels.forward value.val, (compatible value.val).trans value.property⟩
  backward value := ⟨labels.backward value.val,
    (compatible (labels.backward value.val)).symm.trans
      ((congrArg second (labels.right_inverse value.val)).trans value.property)⟩
  left_inverse value := Subtype.ext (labels.left_inverse value.val)
  right_inverse value := Subtype.ext (labels.right_inverse value.val)

noncomputable def permutationCycleInventoryWeight (vertices : FiniteListing V) (inventory : Nat → Nat) : Nat :=
  (tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) inventory).elements.length

noncomputable def rootFixingCycleClassPermutationLabels (vertices : FiniteListing V) (root : V)
    (cycleClass : RootFixingCycleClass vertices root) :
    LabelIso (TagFiber (finiteTagImageTag (rootFixingCycleInventory vertices root)) cycleClass)
      (TagFiber (PermutationOrbitInventory (markedComplementListing vertices (fun vertex => vertex = root)))
        cycleClass.val) :=
  (finiteTagImageRawFiberLabels (rootFixingCycleInventory vertices root) cycleClass).trans
    (tagFiberRelabelLabels (rootFixingCycleInventory vertices root)
      (PermutationOrbitInventory (markedComplementListing vertices (fun vertex => vertex = root)))
      (rootFixingUnmarkedLabels root) (root_fixing_unmarked_inventory vertices root) cycleClass.val)

theorem root_fixing_cycle_class_weight (vertices : FiniteListing V) (root : V)
    (cycleClass : RootFixingCycleClass vertices root) :
    rootFixingCycleClassWeight vertices root cycleClass =
      permutationCycleInventoryWeight (markedComplementListing vertices (fun vertex => vertex = root)) cycleClass.val := by
  let labels := rootFixingCycleClassPermutationLabels vertices root cycleClass
  exact bijection_listing_length
    (tagFiberListing (rootFixingLabelIsoListing vertices root)
      (finiteTagImageTag (rootFixingCycleInventory vertices root)) cycleClass)
    (tagFiberListing (labelIsoListing (markedComplementListing vertices (fun vertex => vertex = root)))
      (PermutationOrbitInventory (markedComplementListing vertices (fun vertex => vertex = root))) cycleClass.val)
    labels.forward labels.backward labels.left_inverse labels.right_inverse

noncomputable def rootExitFixingCycleClassPermutationLabels (vertices : FiniteListing V) (root exit : V)
    (cycleClass : RootExitFixingCycleClass vertices root exit) :
    LabelIso (TagFiber (finiteTagImageTag (rootExitFixingCycleInventory vertices root exit)) cycleClass)
      (TagFiber (PermutationOrbitInventory
        (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit))) cycleClass.val) :=
  (finiteTagImageRawFiberLabels (rootExitFixingCycleInventory vertices root exit) cycleClass).trans
    (tagFiberRelabelLabels (rootExitFixingCycleInventory vertices root exit)
      (PermutationOrbitInventory (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)))
      (rootExitFixingUnmarkedLabels root exit) (root_exit_fixing_unmarked_inventory vertices root exit) cycleClass.val)

theorem root_exit_fixing_cycle_class_weight (vertices : FiniteListing V) (root exit : V)
    (cycleClass : RootExitFixingCycleClass vertices root exit) :
    rootExitFixingCycleClassWeight vertices root exit cycleClass =
      permutationCycleInventoryWeight
        (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)) cycleClass.val := by
  let labels := rootExitFixingCycleClassPermutationLabels vertices root exit cycleClass
  exact bijection_listing_length
    (tagFiberListing (rootExitFixingLabelIsoListing vertices root exit)
      (finiteTagImageTag (rootExitFixingCycleInventory vertices root exit)) cycleClass)
    (tagFiberListing (labelIsoListing
      (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)))
      (PermutationOrbitInventory
        (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit))) cycleClass.val)
    labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal

