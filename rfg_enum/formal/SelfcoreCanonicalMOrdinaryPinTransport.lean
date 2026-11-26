module
public import SelfcoreLiteralActualComponentSourceOrder

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_ordered_subtype_lists_equal_of_values {A : Type} (P : A → Prop)
    (first second : List {a // P a}) (values : first.map Subtype.val=second.map Subtype.val) : first=second := by
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => rfl
    | cons a xs => simp at values
  | cons a xs ih =>
    cases second with
    | nil => simp at values
    | cons b ys =>
      simp only [List.map_cons,List.cons.injEq] at values
      have same : a=b := Subtype.ext values.1
      cases same
      exact congrArg (List.cons a) (ih ys values.2)

theorem selfcore_ordered_subtype_listing_from_ordinary_word
    {A B : Type} (source : FiniteListing A) (target : FiniteListing B) (labels : LabelIso A B)
    (P : A → Prop) (R : B → Prop) [DecidablePred R] (membership : ∀ a,R (labels.forward a) ↔ P a)
    (order : (source.elements.map labels.forward).filter (fun b => decide (R b))=
      target.elements.filter (fun b => decide (R b))) :
    (subtypeListing source P).elements.map (markedSubtypeLabels labels P R membership).forward=
      (subtypeListing target R).elements := by
  change (uniqueList (subtypeVertices P source.elements)).map _=uniqueList (subtypeVertices R target.elements)
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup P source.nodup),
    uniqueList_eq_of_nodup (subtypeVertices_nodup R target.nodup)]
  apply selfcore_ordered_subtype_lists_equal_of_values R
  have moved := congrArg (fun xs : List {b // R b} => xs.map Subtype.val)
    (selfcore_ordered_subtypeVertices_map labels P R membership source.elements)
  rw [subtypeVertices_values] at moved
  exact moved.trans (order.trans (subtypeVertices_values R target.elements).symm)

theorem selfcore_M_source_pinned_ALL_ordinary_order_numeric_coordinates
    {A B : Type} [DecidableEq B] (source : FiniteListing A) (target : FiniteListing B) (labels : LabelIso A B)
    (h child r : A) (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (order : (source.elements.map labels.forward).filter
        (fun b => decide (b≠labels.forward h ∧ b≠labels.forward child ∧ b≠labels.forward r))=
      target.elements.filter
        (fun b => decide (b≠labels.forward h ∧ b≠labels.forward child ∧ b≠labels.forward r))) (a : A) :
    ((selfcoreMSourcePinnedFinLabels target (labels.forward h) (labels.forward child) (labels.forward r)
      (fun same => childDifferent (label_iso_injective labels same))
      (fun same => returnDifferent (label_iso_injective labels same))
      (fun same => returnNotChild (label_iso_injective labels same))).forward (labels.forward a)).val=
      ((selfcoreMSourcePinnedFinLabels source h child r childDifferent returnDifferent returnNotChild).forward a).val := by
  let P := fun a : A => a≠h ∧ a≠child ∧ a≠r
  let R := fun b : B => b≠labels.forward h ∧ b≠labels.forward child ∧ b≠labels.forward r
  have equal : ∀ x y : A,labels.forward x=labels.forward y ↔ x=y :=
    fun x y => ⟨label_iso_injective labels,congrArg labels.forward⟩
  have membership : ∀ a,R (labels.forward a) ↔ P a := by
    intro a
    simp only [P,R,Ne,equal]
  let rows := markedSubtypeLabels labels P R membership
  have ordinaryOrder := @selfcore_ordered_subtype_listing_from_ordinary_word A B source target labels P R
    (fun b => inferInstanceAs (Decidable (b≠labels.forward h ∧ b≠labels.forward child ∧ b≠labels.forward r))) membership order
  have ranks := selfcore_ordered_listing_ALL_numeric_coordinates (subtypeListing source P) (subtypeListing target R) rows ordinaryOrder
  by_cases ath : a=h
  · subst a
    simp [selfcoreMSourcePinnedFinLabels,childDifferent,returnDifferent,returnNotChild,Ne.symm returnDifferent,equal]
  · by_cases atchild : a=child
    · subst a
      simp [selfcoreMSourcePinnedFinLabels,childDifferent,returnDifferent,returnNotChild,Ne.symm returnDifferent,equal,ath]
    · by_cases atr : a=r
      · subst a
        simp [selfcoreMSourcePinnedFinLabels,childDifferent,returnDifferent,returnNotChild,Ne.symm returnDifferent,equal,ath,atchild]
      · have rank := ranks ⟨a,ath,atchild,atr⟩
        simpa [selfcoreMSourcePinnedFinLabels,P,R,rows,markedSubtypeLabels,ath,atchild,atr,equal] using rank

theorem selfcore_M_pin_ALL_numeric_role_congruence {Q : Type} (vertices : FiniteListing Q)
    (h₁ h₂ c₁ c₂ r₁ r₂ : Q) (headers : h₁=h₂) (children : c₁=c₂) (returns : r₁=r₂)
    (firstChild : c₁≠h₁) (secondChild : c₂≠h₂) (firstReturn : h₁≠r₁) (secondReturn : h₂≠r₂)
    (firstNotChild : r₁≠c₁) (secondNotChild : r₂≠c₂) (a : Q) :
    ((selfcoreMSourcePinnedFinLabels vertices h₁ c₁ r₁ firstChild firstReturn firstNotChild).forward a).val=
      ((selfcoreMSourcePinnedFinLabels vertices h₂ c₂ r₂ secondChild secondReturn secondNotChild).forward a).val := by
  cases headers
  cases children
  cases returns
  rfl

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)

noncomputable def selfcoreLiteralActualComponentVertices :=
  quotientListing (optionListing (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices)
    (sccSetoid (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point)))

noncomputable def selfcoreLiteralActualCanonicalMPin :
    LabelIso (Component (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point)))
    (Fin ((subtypeListing (selfcoreLiteralActualComponentVertices level remaining state choice)
      (fun a => a≠(selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨0,by omega⟩ ∧
        a≠(selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨1,by omega⟩ ∧
        a≠(selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨2,by omega⟩)).elements.length+3)) := by
  let labels := selfcoreLiteralActualComponentSourceLabels level remaining state choice
  apply selfcoreMSourcePinnedFinLabels (selfcoreLiteralActualComponentVertices level remaining state choice)
    (labels.backward ⟨0,by omega⟩) (labels.backward ⟨1,by omega⟩) (labels.backward ⟨2,by omega⟩)
  · intro same
    have values := congrArg (fun a => (labels.forward a).val) same
    simp only [labels.right_inverse] at values
    change 1=0 at values
    omega
  · intro same
    have values := congrArg (fun a => (labels.forward a).val) same
    simp only [labels.right_inverse] at values
    change 0=2 at values
    omega
  · intro same
    have values := congrArg (fun a => (labels.forward a).val) same
    simp only [labels.right_inverse] at values
    change 2=1 at values
    omega

theorem selfcore_literal_actual_canonical_M_pin_bound_exact :
    (subtypeListing (selfcoreLiteralActualComponentVertices level remaining state choice)
      (fun a => a≠(selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨0,by omega⟩ ∧
        a≠(selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨1,by omega⟩ ∧
        a≠(selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨2,by omega⟩)).elements.length+3=level.size+3 := by
  let labels := selfcoreLiteralActualComponentSourceLabels level remaining state choice
  let pin := selfcoreLiteralActualCanonicalMPin level remaining state choice
  have pinned := bijection_listing_length (selfcoreLiteralActualComponentVertices level remaining state choice) (finListing _)
    pin.forward pin.backward pin.left_inverse pin.right_inverse
  have native := bijection_listing_length (selfcoreLiteralActualComponentVertices level remaining state choice) (finListing (level.size+3))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [fin_listing_length] at pinned native
  exact pinned.symm.trans native

theorem selfcore_literal_actual_canonical_M_pin_ALL_numeric_transport
    (a : Component (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point))) :
    ((selfcoreLiteralActualCanonicalMPin level remaining state choice).forward a).val=
      ((selfcoreMSourcePinnedFinLabels (finListing (level.size+3)) (⟨0,by omega⟩ : Fin (level.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
        (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
        (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
        (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)).forward
        ((selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward a)).val := by
  let labels := selfcoreLiteralActualComponentSourceLabels level remaining state choice
  have order := selfcore_literal_actual_component_ENTIRE_ordinary_source_order level remaining state choice
  have childDifferent : labels.backward ⟨1,by omega⟩≠labels.backward ⟨0,by omega⟩ := by
    intro same
    have values := congrArg (fun a => (labels.forward a).val) same
    simp only [labels.right_inverse] at values
    change 1=0 at values
    omega
  have returnDifferent : labels.backward ⟨0,by omega⟩≠labels.backward ⟨2,by omega⟩ := by
    intro same
    have values := congrArg (fun a => (labels.forward a).val) same
    simp only [labels.right_inverse] at values
    change 0=2 at values
    omega
  have returnNotChild : labels.backward ⟨2,by omega⟩≠labels.backward ⟨1,by omega⟩ := by
    intro same
    have values := congrArg (fun a => (labels.forward a).val) same
    simp only [labels.right_inverse] at values
    change 2=1 at values
    omega
  have filtered : ((selfcoreLiteralActualComponentVertices level remaining state choice).elements.map labels.forward).filter
      (fun b => decide (b≠labels.forward (labels.backward ⟨0,by omega⟩) ∧ b≠labels.forward (labels.backward ⟨1,by omega⟩) ∧ b≠labels.forward (labels.backward ⟨2,by omega⟩)))=
    (finListing (level.size+3)).elements.filter
      (fun b => decide (b≠labels.forward (labels.backward ⟨0,by omega⟩) ∧ b≠labels.forward (labels.backward ⟨1,by omega⟩) ∧ b≠labels.forward (labels.backward ⟨2,by omega⟩))) := by
    have predicates : (fun b : Fin (level.size+3) => decide (b≠labels.forward (labels.backward ⟨0,by omega⟩) ∧
        b≠labels.forward (labels.backward ⟨1,by omega⟩) ∧ b≠labels.forward (labels.backward ⟨2,by omega⟩)))=
      (fun b => decide (b≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ b≠⟨1,by omega⟩ ∧ b≠⟨2,by omega⟩)) := by
      funext b
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,labels.right_inverse]
    rw [predicates]
    exact order
  have recovered := selfcore_M_source_pinned_ALL_ordinary_order_numeric_coordinates
    (selfcoreLiteralActualComponentVertices level remaining state choice) (finListing (level.size+3)) labels
    (labels.backward ⟨0,by omega⟩) (labels.backward ⟨1,by omega⟩) (labels.backward ⟨2,by omega⟩)
    childDifferent returnDifferent returnNotChild filtered a
  unfold selfcoreLiteralActualCanonicalMPin
  dsimp only
  apply recovered.symm.trans
  apply selfcore_M_pin_ALL_numeric_role_congruence
  · exact labels.right_inverse ⟨0,by omega⟩
  · exact labels.right_inverse ⟨1,by omega⟩
  · exact labels.right_inverse ⟨2,by omega⟩

end

end ReducibleFlow.Formal

