module
public import SelfcoreActualAComponentSourceOrder

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreStandardAOrdinaryVertices (n : Nat) :=
  subtypeListing (finListing (n+2))
    (fun a => a≠(⟨0,by omega⟩ : Fin (n+2)) ∧ a≠⟨1,by omega⟩)

theorem selfcore_standard_A_ENTIRE_ordinary_listing_values (n : Nat) :
    (selfcoreStandardAOrdinaryVertices n).elements.map Subtype.val=(List.finRange n).map (selfcoreFinSuffixLabel n 2) := by
  change (uniqueList (subtypeVertices _ (finListing (n+2)).elements)).map Subtype.val=_
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup _ (finListing (n+2)).nodup),subtypeVertices_values]
  have predicates : (fun a : Fin (n+2) => decide (a≠(⟨0,by omega⟩ : Fin (n+2)) ∧ a≠⟨1,by omega⟩))=
      (fun a => decide (2≤a.val)) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have zero : a≠(⟨0,by omega⟩ : Fin (n+2)) ↔ a.val≠0 := ⟨fun h same => h (Fin.ext same),fun h same => h (congrArg Fin.val same)⟩
    have one : a≠(⟨1,by omega⟩ : Fin (n+2)) ↔ a.val≠1 := ⟨fun h same => h (Fin.ext same),fun h same => h (congrArg Fin.val same)⟩
    rw [zero,one]
    omega
  rw [predicates]
  exact selfcore_finRange_ENTIRE_suffix_order n 2

theorem selfcore_standard_A_ALL_ordinary_native_indices (n : Nat) (a : {a : Fin (n+2) //
    a≠(⟨0,by omega⟩ : Fin (n+2)) ∧ a≠⟨1,by omega⟩}) :
    ((listingLabelIso (selfcoreStandardAOrdinaryVertices n)).forward a).val+2=a.val.val := by
  have zero : a.val.val≠0 := fun same => a.property.1 (Fin.ext same)
  have one : a.val.val≠1 := fun same => a.property.2 (Fin.ext same)
  let index : Fin n := ⟨a.val.val-2,by have bound := a.val.isLt; omega⟩
  have coordinate : selfcoreFinSuffixLabel n 2 index=a.val := by
    apply Fin.ext
    change a.val.val-2+2=a.val.val
    omega
  have original := selfcore_ordered_idxOf_map Subtype.val (fun same => Subtype.ext same)
    (selfcoreStandardAOrdinaryVertices n).elements a
  rw [selfcore_standard_A_ENTIRE_ordinary_listing_values,← coordinate] at original
  have suffix := selfcore_ordered_idxOf_map (selfcoreFinSuffixLabel n 2)
    (fun {a b} same => Fin.ext (by have values := congrArg Fin.val same; change a.val+2=b.val+2 at values; omega))
    (List.finRange n) index
  rw [suffix,selfcore_finRange_ALL_native_indices] at original
  have coordinates : ((listingLabelIso (selfcoreStandardAOrdinaryVertices n)).forward a).val=index.val := original.symm
  rw [coordinates]
  change a.val.val-2+2=a.val.val
  omega

noncomputable def selfcoreStandardFiniteAPin (n : Nat) :=
  selfcoreASourcePinnedFinLabels (finListing (n+2)) (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)

theorem selfcore_standard_finite_A_pin_ALL_numeric_identity (n : Nat) (a : Fin (n+2)) :
    ((selfcoreStandardFiniteAPin n).forward a).val=a.val := by
  have roles := selfcore_A_source_pinned_Fin_ALL_role_coordinates (finListing (n+2))
    (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
  by_cases zero : a=(⟨0,by omega⟩ : Fin (n+2))
  · subst a
    exact congrArg Fin.val roles.1
  · by_cases one : a=(⟨1,by omega⟩ : Fin (n+2))
    · subst a
      exact congrArg Fin.val roles.2
    · have rank := selfcore_standard_A_ALL_ordinary_native_indices n ⟨a,zero,one⟩
      simp only [selfcoreStandardFiniteAPin,selfcoreASourcePinnedFinLabels,dite_eq_right zero,dite_eq_right one]
      exact rank

theorem selfcore_standard_A_source_pin_ALL_numeric_identity (n : Nat) (a : Fin (n+2)) :
    ((selfcoreASourcePinnedFinLabels (finListing (n+2)) (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
  ).forward a).val=a.val :=
  selfcore_standard_finite_A_pin_ALL_numeric_identity n a

theorem selfcore_standard_finite_A_pin_bound_exact (n : Nat) :
    (selfcoreStandardAOrdinaryVertices n).elements.length+2=n+2 := by
  have sizes := selfcore_A_source_pinned_Fin_WHOLE_physical_arity (finListing (n+2))
    (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
  rw [fin_listing_length] at sizes
  exact sizes.symm

theorem selfcore_standard_finite_A_pin_ALL_Fin_identity (n : Nat) (a : Fin (n+2)) :
    Fin.cast (selfcore_standard_finite_A_pin_bound_exact n) ((selfcoreStandardFiniteAPin n).forward a)=a := by
  apply Fin.ext
  exact selfcore_standard_finite_A_pin_ALL_numeric_identity n a

theorem selfcore_A_source_pinned_ALL_ordinary_order_numeric_coordinates
    {A B : Type} [DecidableEq B] (source : FiniteListing A) (target : FiniteListing B) (labels : LabelIso A B)
    (h child : A) (different : child≠h)
    (order : (source.elements.map labels.forward).filter
        (fun b => decide (b≠labels.forward h ∧ b≠labels.forward child))=
      target.elements.filter (fun b => decide (b≠labels.forward h ∧ b≠labels.forward child))) (a : A) :
    ((selfcoreASourcePinnedFinLabels target (labels.forward h) (labels.forward child)
      (fun same => different (label_iso_injective labels same))).forward (labels.forward a)).val=
    ((selfcoreASourcePinnedFinLabels source h child different).forward a).val := by
  let P := fun a : A => a≠h ∧ a≠child
  let R := fun b : B => b≠labels.forward h ∧ b≠labels.forward child
  have equal : ∀ x y : A,labels.forward x=labels.forward y ↔ x=y :=
    fun x y => ⟨label_iso_injective labels,congrArg labels.forward⟩
  have membership : ∀ a,R (labels.forward a) ↔ P a := by
    intro a
    simp only [P,R,Ne,equal]
  let rows := markedSubtypeLabels labels P R membership
  have ordinaryOrder := @selfcore_ordered_subtype_listing_from_ordinary_word A B source target labels P R
    (fun b => inferInstanceAs (Decidable (b≠labels.forward h ∧ b≠labels.forward child))) membership order
  have ranks := selfcore_ordered_listing_ALL_numeric_coordinates (subtypeListing source P) (subtypeListing target R) rows ordinaryOrder
  by_cases ath : a=h
  · subst a
    simp [selfcoreASourcePinnedFinLabels,different,equal]
  · by_cases atchild : a=child
    · subst a
      simp [selfcoreASourcePinnedFinLabels,different,equal,ath]
    · have rank := ranks ⟨a,ath,atchild⟩
      simpa [selfcoreASourcePinnedFinLabels,P,R,rows,markedSubtypeLabels,ath,atchild,equal] using rank

end ReducibleFlow.Formal

