module
public import SelfcoreLiteralOuterAWholeRecovery
public import ComponentAutomorphisms
public import SelectedCounting

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
universe u v

noncomputable def selfcoreOrderedListingRelabel {A : Type u} {B : Type v}
    (source : FiniteListing A) (labels : LabelIso A B) : FiniteListing B where
  elements := source.elements.map labels.forward
  nodup := List.Pairwise.map _ (fun _a _b different same => different (label_iso_injective labels same)) source.nodup
  complete := fun b => List.mem_map.mpr ⟨labels.backward b,source.complete _,labels.right_inverse b⟩

theorem selfcore_ordered_uniqueList_map {A : Type u} {B : Type v}
    (f : A → B) (injective : ∀ {a b},f a=f b → a=b) (xs : List A) :
    (uniqueList xs).map f=uniqueList (xs.map f) := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have members : f a∈uniqueList (xs.map f) ↔ a∈uniqueList xs := by
      rw [mem_uniqueList,mem_uniqueList]
      constructor
      · intro member
        obtain ⟨b,inside,same⟩ := List.mem_map.mp member
        exact injective same ▸ inside
      · intro member
        exact List.mem_map.mpr ⟨a,member,rfl⟩
    rw [uniqueList_cons,List.map_cons,uniqueList_cons]
    by_cases member : a∈uniqueList xs
    · rw [ite_eq_left member,ite_eq_left (members.mpr member)]
      exact ih
    · rw [ite_eq_right member,ite_eq_right (fun seen => member (members.mp seen)),List.map_cons,ih]

theorem selfcore_ordered_idxOf_map {A : Type u} {B : Type v}
    (f : A → B) (injective : ∀ {a b},f a=f b → a=b) (xs : List A) (a : A) :
    (xs.map f).idxOf (f a)=xs.idxOf a := by
  classical
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases same : b=a
    · subst b
      simp
    · have moved : f b≠f a := fun equal => same (injective equal)
      simp [List.idxOf_cons,same,moved,ih]

theorem selfcore_ordered_listing_ALL_numeric_coordinates {A : Type u} {B : Type v}
    (source : FiniteListing A) (target : FiniteListing B) (labels : LabelIso A B)
    (order : source.elements.map labels.forward=target.elements) (a : A) :
    ((listingLabelIso target).forward (labels.forward a)).val=((listingLabelIso source).forward a).val := by
  change target.elements.idxOf (labels.forward a)=source.elements.idxOf a
  rw [← order]
  exact selfcore_ordered_idxOf_map labels.forward (label_iso_injective labels) source.elements a

theorem selfcore_ordered_subtypeVertices_map {A : Type u} {B : Type v}
    (labels : LabelIso A B) (P : A → Prop) (Q : B → Prop)
    (membership : ∀ a,Q (labels.forward a) ↔ P a) (xs : List A) :
    (subtypeVertices P xs).map (markedSubtypeLabels labels P Q membership).forward=
      subtypeVertices Q (xs.map labels.forward) := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases member : P a
    · have moved := (membership a).mpr member
      simpa [subtypeVertices,member,moved,markedSubtypeLabels] using congrArg
        (List.cons ((markedSubtypeLabels labels P Q membership).forward ⟨a,member⟩)) ih
    · have moved : ¬ Q (labels.forward a) := fun seen => member ((membership a).mp seen)
      simpa [subtypeVertices,member,moved] using ih

theorem selfcore_ordered_subtype_listing_map {A : Type u} {B : Type v}
    (source : FiniteListing A) (target : FiniteListing B) (labels : LabelIso A B)
    (order : source.elements.map labels.forward=target.elements)
    (P : A → Prop) (Q : B → Prop) (membership : ∀ a,Q (labels.forward a) ↔ P a) :
    (subtypeListing source P).elements.map (markedSubtypeLabels labels P Q membership).forward=
      (subtypeListing target Q).elements := by
  change (uniqueList (subtypeVertices P source.elements)).map _=uniqueList (subtypeVertices Q target.elements)
  rw [selfcore_ordered_uniqueList_map _ (label_iso_injective (markedSubtypeLabels labels P Q membership))]
  rw [selfcore_ordered_subtypeVertices_map,order]

end ReducibleFlow.Formal

