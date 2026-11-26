module
public import SelfcoreStandardFiniteMPinIdentity

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

 theorem selfcore_quotient_ALL_label_iso_edges {V Q R : Type}
    (E : V → V → Prop) (label : V → Q) (labels : LabelIso Q R) (a b : Q) :
    quotientRelation E label a b ↔
      quotientRelation E (fun x => labels.forward (label x)) (labels.forward a) (labels.forward b) := by
  constructor
  · rintro ⟨different,x,y,atX,atY,edge⟩
    exact ⟨fun same => different (label_iso_injective labels same),x,y,
      congrArg labels.forward atX,congrArg labels.forward atY,edge⟩
  · rintro ⟨different,x,y,atX,atY,edge⟩
    exact ⟨fun same => different (congrArg labels.forward same),x,y,
      label_iso_injective labels atX,label_iso_injective labels atY,edge⟩

 theorem selfcore_pin_cast_ALL_backward_coordinates {Q : Type} {n k : Nat}
    (pin : LabelIso Q (Fin n)) (labels : LabelIso Q (Fin k)) (sizes : n=k)
    (coordinates : ∀ a,Fin.cast sizes (pin.forward a)=labels.forward a) (a : Fin k) :
    labels.forward (pin.backward (Fin.cast sizes.symm a))=a := by
  rw [← coordinates, pin.right_inverse]
  apply Fin.ext
  rfl

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2))
  (choice : selfcoreLiteralNativeChainChoice level remaining state)

 theorem selfcore_literal_actual_M_ENTIRE_physical_quotient :
    quotientRelation (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point)=
    level.graph.val.val.val :=
  selfcore_counted_M_actual_return_quotient_ENTIRE_source_primitive
    (⟨0,by omega⟩ : Fin (level.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame)
    (selfcoreLiteralCrossFrameActualGuard level remaining state choice) choice.snd.val

 theorem selfcore_literal_actual_M_ALL_canonical_quotient_edges
    (a b : Component (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point))) :
    quotientRelation (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
      (componentOf (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
        (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point))) a b ↔
    level.graph.val.val.val
      ((selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward a)
      ((selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward b) := by
  have moved := selfcore_quotient_ALL_label_iso_edges
    (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
    (componentOf (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point)))
    (selfcoreLiteralActualComponentSourceLabels level remaining state choice) a b
  change _ ↔ quotientRelation _
    (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point) _ _ at moved
  have recovered := congrArg (fun E => E
    ((selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward a)
    ((selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward b))
    (selfcore_literal_actual_M_ENTIRE_physical_quotient level remaining state choice)
  exact moved.trans (Iff.of_eq recovered)

noncomputable def selfcoreLiteralActualCanonicalPinnedMRelation : Fin (level.size+3) → Fin (level.size+3) → Prop :=
  fun a b => quotientRelation (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
    (componentOf (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point)))
    ((selfcoreLiteralActualCanonicalMPin level remaining state choice).backward
      (Fin.cast (selfcore_literal_actual_canonical_M_pin_bound_exact level remaining state choice).symm a))
    ((selfcoreLiteralActualCanonicalMPin level remaining state choice).backward
      (Fin.cast (selfcore_literal_actual_canonical_M_pin_bound_exact level remaining state choice).symm b))

 theorem selfcore_literal_actual_canonical_M_ENTIRE_pinned_primitive_relation :
    selfcoreLiteralActualCanonicalPinnedMRelation level remaining state choice=level.graph.val.val.val := by
  funext a b
  apply propext
  have edges := selfcore_literal_actual_M_ALL_canonical_quotient_edges level remaining state choice
    ((selfcoreLiteralActualCanonicalMPin level remaining state choice).backward
      (Fin.cast (selfcore_literal_actual_canonical_M_pin_bound_exact level remaining state choice).symm a))
    ((selfcoreLiteralActualCanonicalMPin level remaining state choice).backward
      (Fin.cast (selfcore_literal_actual_canonical_M_pin_bound_exact level remaining state choice).symm b))
  have coords := selfcore_pin_cast_ALL_backward_coordinates
    (selfcoreLiteralActualCanonicalMPin level remaining state choice)
    (selfcoreLiteralActualComponentSourceLabels level remaining state choice)
    (selfcore_literal_actual_canonical_M_pin_bound_exact level remaining state choice)
    (selfcore_literal_actual_canonical_M_pin_ALL_Fin_source_coordinates level remaining state choice)
  rw [coords a,coords b] at edges
  exact edges

noncomputable def selfcoreLiteralActualCanonicalPinnedMPrimitive :
    FlatMarkedWholeIsGraph (Fin (level.size+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ := by
  let relation := selfcoreLiteralActualCanonicalPinnedMRelation level remaining state choice
  have recovered : relation=level.graph.val.val.val :=
    selfcore_literal_actual_canonical_M_ENTIRE_pinned_primitive_relation level remaining state choice
  have flat : Strong relation ∧ Acyclic (deleteVertex relation (⟨0,by omega⟩ : Fin (level.size+3))) ∧ Loopless relation := by
    rw [recovered]
    exact level.graph.val.val.property
  let graph : FlatStrongGraph (Fin (level.size+3)) ⟨0,by omega⟩ := ⟨relation,flat⟩
  have graphEq : graph=level.graph.val.val := Subtype.ext recovered
  have valid : T1T2Collapse graph.val (⟨1,by omega⟩ : Fin (level.size+3)) := by
    rw [graphEq]
    exact level.graph.val.property
  let primitive : FlatMarkedWholeValidGraph (Fin (level.size+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ := ⟨graph,valid⟩
  have primitiveEq : primitive=level.graph.val := Subtype.ext graphEq
  exact ⟨primitive,by rw [primitiveEq]; exact level.graph.property⟩

 theorem selfcore_literal_actual_canonical_M_ENTIRE_primitive_package :
    selfcoreLiteralActualCanonicalPinnedMPrimitive level remaining state choice=level.graph := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact selfcore_literal_actual_canonical_M_ENTIRE_pinned_primitive_relation level remaining state choice

end
end ReducibleFlow.Formal

