module
public import SelfcoreOrderedMarkedLevelTransport
public import SelfcoreMSourcePinnedFinLabels
public import SelfcorePhysicalAPrimitiveNormalization

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
universe u v

theorem selfcore_A_source_pinned_ALL_ordered_numeric_coordinates
    {Q C : Type} (vertices : FiniteListing Q) (labels : LabelIso Q C)
    (h child : Q) (different : child≠h) (a : Q) :
    ((selfcoreASourcePinnedFinLabels (selfcoreOrderedListingRelabel vertices labels) (labels.forward h) (labels.forward child) (fun same => different (label_iso_injective labels same))).forward (labels.forward a)).val=
      ((selfcoreASourcePinnedFinLabels vertices h child different).forward a).val := by
  let P := fun a : Q => a≠h ∧ a≠child
  let R := fun b : C => b≠labels.forward h ∧ b≠labels.forward child
  have equal : ∀ x y : Q,labels.forward x=labels.forward y ↔ x=y :=
    fun x y => ⟨label_iso_injective labels,congrArg labels.forward⟩
  have membership : ∀ a,R (labels.forward a) ↔ P a := by
    intro a
    simp only [P,R,Ne,equal]
  let rows := markedSubtypeLabels labels P R membership
  have order := selfcore_ordered_subtype_listing_map vertices (selfcoreOrderedListingRelabel vertices labels) labels rfl P R membership
  have ranks := selfcore_ordered_listing_ALL_numeric_coordinates (subtypeListing vertices P)
    (subtypeListing (selfcoreOrderedListingRelabel vertices labels) R) rows order
  by_cases ath : a=h
  · subst a
    simp [selfcoreASourcePinnedFinLabels,different,equal]
  ·
    by_cases atchild : a=child
    · subst a
      simp [selfcoreASourcePinnedFinLabels,different,equal,ath]
    ·
      have rank := ranks ⟨a,ath,atchild⟩
      simpa [selfcoreASourcePinnedFinLabels,P,R,rows,markedSubtypeLabels,ath,atchild,equal] using rank

theorem selfcore_M_source_pinned_ALL_ordered_numeric_coordinates
    {Q : Type u} {C : Type v} (vertices : FiniteListing Q) (labels : LabelIso Q C)
    (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child) (a : Q) :
    ((selfcoreMSourcePinnedFinLabels (selfcoreOrderedListingRelabel vertices labels) (labels.forward h) (labels.forward child) (labels.forward r) (fun same => childDifferent (label_iso_injective labels same)) (fun same => returnDifferent (label_iso_injective labels same)) (fun same => returnNotChild (label_iso_injective labels same))).forward (labels.forward a)).val=
      ((selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild).forward a).val := by
  let P := fun a : Q => a≠h ∧ a≠child ∧ a≠r
  let R := fun b : C => b≠labels.forward h ∧ b≠labels.forward child ∧ b≠labels.forward r
  have equal : ∀ x y : Q,labels.forward x=labels.forward y ↔ x=y :=
    fun x y => ⟨label_iso_injective labels,congrArg labels.forward⟩
  have membership : ∀ a,R (labels.forward a) ↔ P a := by
    intro a
    simp only [P,R,Ne,equal]
  let rows := markedSubtypeLabels labels P R membership
  have order := selfcore_ordered_subtype_listing_map vertices (selfcoreOrderedListingRelabel vertices labels) labels rfl P R membership
  have ranks := selfcore_ordered_listing_ALL_numeric_coordinates (subtypeListing vertices P)
    (subtypeListing (selfcoreOrderedListingRelabel vertices labels) R) rows order
  by_cases ath : a=h
  · subst a
    simp [selfcoreMSourcePinnedFinLabels,childDifferent,returnDifferent,returnNotChild,Ne.symm returnDifferent,equal]
  ·
    by_cases atchild : a=child
    · subst a
      simp [selfcoreMSourcePinnedFinLabels,childDifferent,returnDifferent,returnNotChild,Ne.symm returnDifferent,equal,ath]
    ·
      by_cases atr : a=r
      · subst a
        simp [selfcoreMSourcePinnedFinLabels,childDifferent,returnDifferent,returnNotChild,Ne.symm returnDifferent,equal,ath,atchild]
      ·
        have rank := ranks ⟨a,ath,atchild,atr⟩
        simpa [selfcoreMSourcePinnedFinLabels,P,R,rows,markedSubtypeLabels,ath,atchild,atr,equal] using rank

theorem selfcore_A_source_pinned_ALL_ordered_Fin_coordinates
    {Q C : Type} (vertices : FiniteListing Q) (labels : LabelIso Q C)
    (h child : Q) (different : child≠h) :
    ∃ sizes : (subtypeListing vertices (fun a => a≠h ∧ a≠child)).elements.length+2=
      (subtypeListing (selfcoreOrderedListingRelabel vertices labels) (fun a => a≠labels.forward h ∧ a≠labels.forward child)).elements.length+2,
      ∀ a : Q,Fin.cast sizes.symm ((selfcoreASourcePinnedFinLabels (selfcoreOrderedListingRelabel vertices labels) (labels.forward h) (labels.forward child) (fun same => different (label_iso_injective labels same))).forward (labels.forward a))=
        (selfcoreASourcePinnedFinLabels vertices h child different).forward a := by
  have firstArity := selfcore_A_source_pinned_Fin_WHOLE_physical_arity vertices h child different
  have secondArity := selfcore_A_source_pinned_Fin_WHOLE_physical_arity (selfcoreOrderedListingRelabel vertices labels) (labels.forward h) (labels.forward child) (fun same => different (label_iso_injective labels same))
  have mapped : vertices.elements.length=(selfcoreOrderedListingRelabel vertices labels).elements.length := by
    simp only [selfcoreOrderedListingRelabel,List.length_map]
  refine ⟨firstArity.symm.trans (mapped.trans secondArity),?_⟩
  intro a
  apply Fin.ext
  exact selfcore_A_source_pinned_ALL_ordered_numeric_coordinates vertices labels h child different a

theorem selfcore_M_source_pinned_ALL_ordered_Fin_coordinates
    {Q : Type u} {C : Type v} (vertices : FiniteListing Q) (labels : LabelIso Q C)
    (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child) :
    ∃ sizes : (subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3=
      (subtypeListing (selfcoreOrderedListingRelabel vertices labels) (fun a => a≠labels.forward h ∧ a≠labels.forward child ∧ a≠labels.forward r)).elements.length+3,
      ∀ a : Q,Fin.cast sizes.symm ((selfcoreMSourcePinnedFinLabels (selfcoreOrderedListingRelabel vertices labels) (labels.forward h) (labels.forward child) (labels.forward r) (fun same => childDifferent (label_iso_injective labels same)) (fun same => returnDifferent (label_iso_injective labels same)) (fun same => returnNotChild (label_iso_injective labels same))).forward (labels.forward a))=
        (selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild).forward a := by
  have firstArity := selfcore_M_source_pinned_Fin_exact_WHOLE_physical_arity vertices h child r childDifferent returnDifferent returnNotChild
  have secondArity := selfcore_M_source_pinned_Fin_exact_WHOLE_physical_arity (selfcoreOrderedListingRelabel vertices labels) (labels.forward h) (labels.forward child) (labels.forward r) (fun same => childDifferent (label_iso_injective labels same)) (fun same => returnDifferent (label_iso_injective labels same)) (fun same => returnNotChild (label_iso_injective labels same))
  have mapped : vertices.elements.length=(selfcoreOrderedListingRelabel vertices labels).elements.length := by
    simp only [selfcoreOrderedListingRelabel,List.length_map]
  refine ⟨firstArity.symm.trans (mapped.trans secondArity),?_⟩
  intro a
  apply Fin.ext
  exact selfcore_M_source_pinned_ALL_ordered_numeric_coordinates vertices labels h child r childDifferent returnDifferent returnNotChild a

end ReducibleFlow.Formal

