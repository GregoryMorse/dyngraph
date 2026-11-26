module
public import FiniteLabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {W : Type v}

noncomputable def doublyPointedLabelIso (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) (h x : V) (j y : W) : LabelIso V W :=
  let first := equalSizeRootedLabelIso source target same h j
  first.trans (swapLabelIso (first.forward x) y)

theorem doubly_pointed_labels_exit (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) (h x : V) (j y : W) :
    (doublyPointedLabelIso source target same h x j y).forward x = y :=
  swap_labels_first _ y

theorem doubly_pointed_labels_root (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) (h x : V) (j y : W)
    (firstDifferent : h ≠ x) (secondDifferent : j ≠ y) :
    (doublyPointedLabelIso source target same h x j y).forward h = j := by
  classical
  let first := equalSizeRootedLabelIso source target same h j
  have atRoot : first.forward h = j := equal_size_rooted_labels source target same
  have distinct : j ≠ first.forward x := fun equal => firstDifferent
    (label_iso_injective first (atRoot.trans equal))
  change swapLabels (first.forward x) y (first.forward h) = j
  rw [atRoot]
  simp only [swapLabels, if_neg distinct, if_neg secondDifferent]

end ReducibleFlow.Formal

