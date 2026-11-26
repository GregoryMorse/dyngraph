module
public import SelfcoreWholeMarkedMExtractionReadiness

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_ordered_subtype_filterMap_preserved {A B : Type}
    (vertices : FiniteListing A) (P : A → Prop) (f : A → Option B)
    (removed : ∀ a,¬ P a → f a=none) :
    (subtypeListing vertices P).elements.filterMap (fun a => f a.val)=vertices.elements.filterMap f := by
  change (uniqueList (subtypeVertices P vertices.elements)).filterMap _=_
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup P vertices.nodup)]
  have all : ∀ xs : List A,(subtypeVertices P xs).filterMap (fun a => f a.val)=xs.filterMap f := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases member : P a
      · simp only [subtypeVertices,dite_eq_left member,List.filterMap_cons]
        simp only [subtypeVertices] at ih
        rw [ih]
      · simp only [subtypeVertices,dite_eq_right member,List.filterMap_cons,removed a member]
        exact ih
  exact all vertices.elements

def selfcoreNativeOneChildOldDecode {Q C : Type} (child : Q) : SelfcoreNativeOneChildCarrier Q child C → Option C
  | .inl _ => none
  | .inr a => some a

theorem selfcore_native_one_child_ENTIRE_old_body_order {Q C : Type}
    (targets : FiniteListing Q) (body : FiniteListing C) (child : Q) :
    (sumListing (subtypeListing targets (fun q => q≠child)) body).elements.filterMap
      (selfcoreNativeOneChildOldDecode child)=body.elements := by
  change ((subtypeListing targets (fun q => q≠child)).elements.map Sum.inl ++ body.elements.map Sum.inr).filterMap _=_
  simp only [List.filterMap_append,List.filterMap_map,Function.comp_def,selfcoreNativeOneChildOldDecode]
  simp

theorem selfcore_native_return_ENTIRE_old_body_order {Q C : Type}
    (targets : FiniteListing Q) (body : FiniteListing C) (child r : Q) (point : C) (different : r≠child) :
    (subtypeListing (sumListing (subtypeListing targets (fun q => q≠child)) body)
      (fun a => a≠selfcoreNativeOneChildEntry child point r)).elements.filterMap
        (fun a => selfcoreNativeOneChildOldDecode child a.val)=body.elements := by
  have retained := selfcore_ordered_subtype_filterMap_preserved
    (sumListing (subtypeListing targets (fun q => q≠child)) body)
    (fun a => a≠selfcoreNativeOneChildEntry child point r) (selfcoreNativeOneChildOldDecode child) (by
      intro a removed
      have same : a=selfcoreNativeOneChildEntry child point r := Classical.byContradiction removed
      rw [same]
      simp only [selfcoreNativeOneChildEntry,dite_eq_right different,selfcoreNativeOneChildOldDecode])
  exact retained.trans (selfcore_native_one_child_ENTIRE_old_body_order targets body child)

noncomputable def selfcoreLiteralActualAdvanceOldDecode
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier → Option state.carrier :=
  fun a => selfcoreNativeOneChildOldDecode (⟨1,by omega⟩ : Fin (level.size+3)) a.val

theorem selfcore_literal_actual_advance_ENTIRE_old_body_order
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices.elements.filterMap
      (selfcoreLiteralActualAdvanceOldDecode level remaining state choice)=state.vertices.elements :=
  selfcore_native_return_ENTIRE_old_body_order (finListing (level.size+3)) state.vertices
    (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point
    (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)

noncomputable def selfcoreLiteralWholeOriginalBodyDecode :
    (levels : List SelfcoreLiteralMLevel) → (state : SelfcoreNativeChainState (levels.length+1)) →
      (code : SelfcoreLiteralNativeChainCode levels state) →
        (selfcoreLiteralNativeChainProduce levels state code).carrier → Option state.carrier
  | [],_,_ => some
  | level::remaining,state,code => fun a =>
      (selfcoreLiteralWholeOriginalBodyDecode remaining
        (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd a).bind
          (selfcoreLiteralActualAdvanceOldDecode level remaining state code.fst)
termination_by structural levels => levels

theorem selfcore_literal_WHOLE_ENTIRE_original_body_order
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
    (selfcoreLiteralNativeChainProduce levels state code).vertices.elements.filterMap
      (selfcoreLiteralWholeOriginalBodyDecode levels state code)=state.vertices.elements := by
  induction levels with
  | nil => simp [selfcoreLiteralNativeChainProduce,selfcoreLiteralWholeOriginalBodyDecode]
  | cons level remaining ih =>
    change (selfcoreLiteralNativeChainProduce remaining
      (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd).vertices.elements.filterMap
        (fun a => (selfcoreLiteralWholeOriginalBodyDecode remaining
          (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd a).bind
            (selfcoreLiteralActualAdvanceOldDecode level remaining state code.fst))=state.vertices.elements
    rw [← List.filterMap_filterMap,ih]
    exact selfcore_literal_actual_advance_ENTIRE_old_body_order level remaining state code.fst

theorem selfcore_literal_WHOLE_outer_ENTIRE_original_body_order
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat) :
    (sumListing (subtypeListing (finListing (size+2)) (fun q => q≠(⟨1,by omega⟩ : Fin (size+2))))
      (selfcoreLiteralNativeChainProduce levels state code).vertices).elements.filterMap
      (fun a => (selfcoreNativeOneChildOldDecode (⟨1,by omega⟩ : Fin (size+2)) a).bind
        (selfcoreLiteralWholeOriginalBodyDecode levels state code))=state.vertices.elements := by
  rw [← List.filterMap_filterMap,selfcore_native_one_child_ENTIRE_old_body_order]
  exact selfcore_literal_WHOLE_ENTIRE_original_body_order levels state code

end ReducibleFlow.Formal

