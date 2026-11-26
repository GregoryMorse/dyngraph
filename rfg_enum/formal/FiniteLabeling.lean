module
public import ConeLabelCounting
public import FocusRelabeling
public import Init.Data.List.Find
public import Init.Data.List.Nat.Pairwise

@[expose] public section

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {W : Type w} {U : Type z}

def LabelIso.trans (first : LabelIso V W) (second : LabelIso W U) : LabelIso V U where
  forward := fun v => second.forward (first.forward v)
  backward := fun v => first.backward (second.backward v)
  left_inverse := by
    intro v
    rw [second.left_inverse, first.left_inverse]
  right_inverse := by
    intro v
    rw [first.right_inverse, second.right_inverse]

def finLabelIso {first second : Nat} (same : first = second) : LabelIso (Fin first) (Fin second) where
  forward := Fin.cast same
  backward := Fin.cast same.symm
  left_inverse := fun _ => Fin.ext rfl
  right_inverse := fun _ => Fin.ext rfl

/-- A duplicate-free complete listing supplies an explicit finite label
coordinate system; its order changes labels but not any counted family. -/
noncomputable def listingLabelIso (listing : FiniteListing V) : LabelIso V (Fin listing.elements.length) := by
  classical
  exact {
    forward := fun v => ⟨listing.elements.idxOf v, List.idxOf_lt_length_of_mem (listing.complete v)⟩
    backward := fun i => listing.elements[i.val]'i.isLt
    left_inverse := fun v => List.getElem_idxOf (List.idxOf_lt_length_of_mem (listing.complete v))
    right_inverse := fun i => Fin.ext (listing.nodup.idxOf_getElem i.val i.isLt) }

noncomputable def equalSizeLabelIso (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) : LabelIso V W :=
  (listingLabelIso source).trans ((finLabelIso same).trans (listingLabelIso target).symm)

noncomputable def equalSizeRootedLabelIso (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) (h : V) (j : W) : LabelIso V W :=
  let labels := equalSizeLabelIso source target same
  labels.trans (swapLabelIso (labels.forward h) j)

theorem equal_size_rooted_labels {h : V} {j : W} (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) :
    (equalSizeRootedLabelIso source target same h j).forward h = j :=
  swap_labels_first _ j

theorem finite_listing_positive (listing : FiniteListing V) (h : V) : 0 < listing.elements.length := by
  have index := (listingLabelIso listing).forward h
  exact Nat.zero_lt_of_lt index.isLt

theorem flat_graph_count_equal_size (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) (h : V) (j : W) :
    finiteCardinality ⟨validFlatGraphListing source h⟩ =
      finiteCardinality ⟨validFlatGraphListing target j⟩ :=
  flat_graph_count_relabel source target (equalSizeRootedLabelIso source target same h j)
    (equal_size_rooted_labels source target same)

theorem rooted_cone_count_equal_size (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) (h : V) (j : W) :
    finiteCardinality ⟨rootedConeDataListing source h⟩ =
      finiteCardinality ⟨rootedConeDataListing target j⟩ :=
  rooted_cone_count_relabel source target (equalSizeRootedLabelIso source target same h j)
    (equal_size_rooted_labels source target same)

theorem focus_assembly_count_equal_size (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) :
    finiteCardinality ⟨focusAssemblyListing source⟩ = finiteCardinality ⟨focusAssemblyListing target⟩ :=
  focus_assembly_count_relabel source target (equalSizeLabelIso source target same)

end ReducibleFlow.Formal

