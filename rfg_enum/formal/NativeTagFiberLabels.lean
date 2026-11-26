module
public import ColoredLabelIsomorphisms

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w
variable {V : Type u} {W : Type v} {I : Type w}

/-- Native coordinates in a supplied finite listing. The equality
instance is explicit runtime data, rather than a classical selection. -/
def nativeListingLabels [DecidableEq V] (vertices : FiniteListing V) :
    LabelIso V (Fin vertices.elements.length) where
  forward vertex := ⟨vertices.elements.idxOf vertex, List.idxOf_lt_length_of_mem (vertices.complete vertex)⟩
  backward index := vertices.elements[index.val]
  left_inverse vertex := List.getElem_idxOf (List.idxOf_lt_length_of_mem (vertices.complete vertex))
  right_inverse index := Fin.ext (vertices.nodup.idxOf_getElem index.val index.isLt)

def nativeEqualSizeLabels [DecidableEq V] [DecidableEq W]
    (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) : LabelIso V W :=
  (nativeListingLabels source).trans ((finLabelIso same).trans (nativeListingLabels target).symm)

def nativeTagFiberListing [DecidableEq I] (vertices : FiniteListing V) (tag : V → I) (color : I) :
    FiniteListing (TagFiber tag color) where
  elements := (vertices.elements.filter (fun vertex => decide (tag vertex = color))).attach.map
    (fun vertex => ⟨vertex.val, of_decide_eq_true
      (show decide (tag vertex.val = color) = true from
        (List.mem_filter (p := fun v : V => decide (tag v = color))).mp vertex.property |>.2)⟩)
  nodup := by
    have mapped : (((vertices.elements.filter (fun vertex => decide (tag vertex = color))).attach.map
        (fun vertex => (⟨vertex.val, of_decide_eq_true
          (show decide (tag vertex.val = color) = true from
            (List.mem_filter (p := fun v : V => decide (tag v = color))).mp vertex.property |>.2)⟩ :
          TagFiber tag color))).map Subtype.val).Nodup := by
      simp only [List.map_map, Function.comp_def]
      change ((vertices.elements.filter (fun vertex => decide (tag vertex = color))).attach.map Subtype.val).Nodup
      rw [List.attach_map_subtype_val]
      exact vertices.nodup.filter _
    exact List.Pairwise.of_map Subtype.val
      (fun a b different same => different (congrArg Subtype.val same)) mapped
  complete vertex := List.mem_map.mpr
    ⟨⟨vertex.val, List.mem_filter.mpr ⟨vertices.complete vertex.val, by simp only [vertex.property, decide_true]⟩⟩,
      List.mem_attach _ _, rfl⟩

theorem native_tag_fiber_listing_length [DecidableEq I]
    (vertices : FiniteListing V) (tag : V → I) (color : I) :
    (nativeTagFiberListing vertices tag color).elements.length =
      (vertices.elements.filter (fun vertex => decide (tag vertex = color))).length := by
  unfold nativeTagFiberListing
  exact (List.length_map _).trans List.length_attach

theorem native_tag_fiber_semantic_length [DecidableEq I]
    (vertices : FiniteListing V) (tag : V → I) (color : I) :
    (vertices.elements.filter (fun vertex => decide (tag vertex = color))).length =
      (tagFiberListing vertices tag color).elements.length :=
  (native_tag_fiber_listing_length vertices tag color).symm.trans
    (listing_length_independent (nativeTagFiberListing vertices tag color) (tagFiberListing vertices tag color))

/-- Equal literal bucket lengths give a native label allocation. Rank
within each source bucket maps to the same rank in the target bucket. -/
def nativeEqualTagLabels [DecidableEq V] [DecidableEq W] [DecidableEq I]
    (source : FiniteListing V) (target : FiniteListing W) (sourceTag : V → I) (targetTag : W → I)
    (same : ∀ color, (source.elements.filter (fun vertex => decide (sourceTag vertex = color))).length =
      (target.elements.filter (fun vertex => decide (targetTag vertex = color))).length) :
    ColoredLabelIso sourceTag targetTag :=
  ⟨(tagFiberCoordinates sourceTag).trans
    ((fiberwiseLabelIso (fun color => nativeEqualSizeLabels
      (V := {vertex : V // sourceTag vertex = color}) (W := {vertex : W // targetTag vertex = color})
      (nativeTagFiberListing source sourceTag color) (nativeTagFiberListing target targetTag color)
      ((native_tag_fiber_listing_length source sourceTag color).trans
        ((same color).trans (native_tag_fiber_listing_length target targetTag color).symm)))).trans
      (tagFiberCoordinates targetTag).symm),
    fun vertex => ((nativeEqualSizeLabels
      (V := {v : V // sourceTag v = sourceTag vertex}) (W := {v : W // targetTag v = sourceTag vertex})
      (nativeTagFiberListing source sourceTag (sourceTag vertex))
      (nativeTagFiberListing target targetTag (sourceTag vertex))
      ((native_tag_fiber_listing_length source sourceTag (sourceTag vertex)).trans
        ((same (sourceTag vertex)).trans
          (native_tag_fiber_listing_length target targetTag (sourceTag vertex)).symm))).forward ⟨vertex, rfl⟩).property⟩

theorem native_equal_tag_labels_preserve [DecidableEq V] [DecidableEq W] [DecidableEq I]
    (source : FiniteListing V) (target : FiniteListing W) (sourceTag : V → I) (targetTag : W → I)
    (same : ∀ color, (source.elements.filter (fun vertex => decide (sourceTag vertex = color))).length =
      (target.elements.filter (fun vertex => decide (targetTag vertex = color))).length) (vertex : V) :
    targetTag ((nativeEqualTagLabels source target sourceTag targetTag same).val.forward vertex) = sourceTag vertex :=
  (nativeEqualTagLabels source target sourceTag targetTag same).property vertex

theorem native_colored_label_bucket_sizes [DecidableEq I]
    (source : FiniteListing V) (target : FiniteListing W) (sourceTag : V → I) (targetTag : W → I)
    (labels : ColoredLabelIso sourceTag targetTag) (color : I) :
    (source.elements.filter (fun vertex => decide (sourceTag vertex = color))).length =
      (target.elements.filter (fun vertex => decide (targetTag vertex = color))).length :=
  (native_tag_fiber_semantic_length source sourceTag color).trans
    ((colored_label_fiber_sizes source target sourceTag targetTag labels color).trans
      (native_tag_fiber_semantic_length target targetTag color).symm)

end ReducibleFlow.Formal

