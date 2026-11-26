module
public import SelfcoreOriginalOuterACompletePinnedCodeUnique
public import SelfcoreOrderedSourcePinning

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_ordered_filtered_subtype_source_word
    {A B : Type} (vertices : FiniteListing A) (P : A → Prop) (f : A → B) (ordinary : B → Prop)
    (kept : ∀ a,ordinary (f a) → P a) :
    ((subtypeListing vertices P).elements.map (fun a => f a.val)).filter (fun b => decide (ordinary b))=
      (vertices.elements.map f).filter (fun b => decide (ordinary b)) := by
  change ((uniqueList (subtypeVertices P vertices.elements)).map _).filter _=_
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup P vertices.nodup)]
  have all : ∀ xs : List A,((subtypeVertices P xs).map (fun a => f a.val)).filter (fun b => decide (ordinary b))=
      (xs.map f).filter (fun b => decide (ordinary b)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases member : P a
      · by_cases selected : ordinary (f a)
        · simpa [subtypeVertices,member,selected] using congrArg (List.cons (f a)) ih
        · simpa [subtypeVertices,member,selected] using ih
      · have removed : ¬ ordinary (f a) := fun seen => member (kept a seen)
        simpa [subtypeVertices,member,removed] using ih
  exact all vertices.elements

theorem selfcore_ordered_constant_source_word_removed
    {A B : Type} (xs : List A) (b : B) (ordinary : B → Prop) (removed : ¬ ordinary b) :
    (xs.map (fun _ => b)).filter (fun a => decide (ordinary a))=[] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [removed,ih]

theorem selfcore_ordered_option_listing_exact {A : Type} (vertices : FiniteListing A) :
    (optionListing vertices).elements=none::vertices.elements.map some := by
  have tail : (vertices.elements.map some).Nodup :=
    List.Pairwise.map _ (fun _ _ different same => different (Option.some.inj same)) vertices.nodup
  exact uniqueList_eq_of_nodup (List.nodup_cons.mpr ⟨by simp,tail⟩)

theorem selfcore_native_one_child_ENTIRE_ordinary_source_word
    {Q C : Type} (targets : FiniteListing Q) (body : FiniteListing C) (child : Q)
    (ordinary : Q → Prop) (childRemoved : ¬ ordinary child) :
    ((sumListing (subtypeListing targets (fun q => q≠child)) body).elements.map
      (selfcoreNativeOneChildLabel child)).filter (fun q => decide (ordinary q))=
      targets.elements.filter (fun q => decide (ordinary q)) := by
  change (((subtypeListing targets (fun q => q≠child)).elements.map Sum.inl ++ body.elements.map Sum.inr).map
    (selfcoreNativeOneChildLabel child)).filter _=_
  simp only [List.map_append,List.map_map,Function.comp_def,selfcoreNativeOneChildLabel,List.filter_append]
  rw [selfcore_ordered_constant_source_word_removed body.elements child ordinary childRemoved,List.append_nil]
  simpa only [id_eq,List.map_id] using selfcore_ordered_filtered_subtype_source_word targets (fun q => q≠child) id ordinary
    (fun q seen same => childRemoved (same ▸ seen))

theorem selfcore_ordered_uniqueList_filter_source_word {A : Type} (xs : List A) (keep : A → Bool) :
    uniqueList (xs.filter keep)=(uniqueList xs).filter keep := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have members : a∈uniqueList (xs.filter keep) ↔ a∈uniqueList xs ∧ keep a=true := by
      simp only [mem_uniqueList,List.mem_filter]
    by_cases seen : keep a=true
    · by_cases member : a∈uniqueList xs
      · have moved := members.mpr ⟨member,seen⟩
        simp [uniqueList_cons,List.filter_cons,seen,member,moved,ih]
      · have moved : a∉uniqueList (xs.filter keep) := fun h => member (members.mp h).1
        simp [uniqueList_cons,List.filter_cons,seen,member,moved,ih]
    · by_cases member : a∈uniqueList xs <;>
        simp [uniqueList_cons,List.filter_cons,seen,member,ih]

noncomputable def selfcoreNativeReturnPhysicalSourceLabel {Q C : Type} (child r : Q) (point : C) :
    Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} → Q
  | none => r
  | some a => selfcoreNativeOneChildLabel child a.val

theorem selfcore_native_return_ENTIRE_ordinary_source_word
    {Q C : Type} (targets : FiniteListing Q) (body : FiniteListing C) (child r : Q) (point : C)
    (ordinary : Q → Prop) (childRemoved : ¬ ordinary child) (returnRemoved : ¬ ordinary r) :
    ((optionListing (subtypeListing
      (sumListing (subtypeListing targets (fun q => q≠child)) body)
      (fun a => a≠selfcoreNativeOneChildEntry child point r))).elements.map
        (selfcoreNativeReturnPhysicalSourceLabel child r point)).filter (fun q => decide (ordinary q))=
      targets.elements.filter (fun q => decide (ordinary q)) := by
  rw [selfcore_ordered_option_listing_exact]
  simp only [List.map_cons,List.map_map,selfcoreNativeReturnPhysicalSourceLabel,List.filter_cons]
  simp only [returnRemoved,decide_false,Bool.false_eq_true,ite_false]
  have kept : ∀ a : SelfcoreNativeOneChildCarrier Q child C,
      ordinary (selfcoreNativeOneChildLabel child a) → a≠selfcoreNativeOneChildEntry child point r := by
    intro a seen same
    rw [same,selfcore_native_one_child_ALL_entries_exact] at seen
    exact returnRemoved seen
  exact (selfcore_ordered_filtered_subtype_source_word _ _ (selfcoreNativeOneChildLabel child) ordinary kept).trans
    (selfcore_native_one_child_ENTIRE_ordinary_source_word targets body child ordinary childRemoved)

theorem selfcore_literal_M_ENTIRE_actual_ordinary_physical_source_word
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    ((optionListing (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices).elements.map
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point)).filter
        (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩))=
    (finListing (level.size+3)).elements.filter
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩)) := by
  let ordinary : Fin (level.size+3) → Prop := fun q => q≠⟨0,by omega⟩ ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩
  have childRemoved : ¬ ordinary ⟨1,by omega⟩ := by
    rintro ⟨_,impossible,_⟩
    exact impossible rfl
  have returnRemoved : ¬ ordinary ⟨2,by omega⟩ := by
    rintro ⟨_,_,impossible⟩
    exact impossible rfl
  have predicates : (fun q => @decide (ordinary q) (Classical.propDecidable (ordinary q)))=
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩)) := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rfl
  rw [← predicates]
  exact selfcore_native_return_ENTIRE_ordinary_source_word (finListing (level.size+3)) state.vertices
    (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point ordinary childRemoved returnRemoved

theorem selfcore_literal_M_LAST_dedup_ENTIRE_ordinary_physical_source_order
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    (uniqueList ((optionListing (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices).elements.map
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point))).filter
        (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩))=
    (finListing (level.size+3)).elements.filter
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩)) := by
  rw [← selfcore_ordered_uniqueList_filter_source_word,
    selfcore_literal_M_ENTIRE_actual_ordinary_physical_source_word]
  exact uniqueList_eq_of_nodup ((finListing (level.size+3)).nodup.sublist List.filter_sublist)

end ReducibleFlow.Formal

