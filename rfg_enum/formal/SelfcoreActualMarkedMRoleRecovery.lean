module
public import SelfcoreCanonicalAPrimitiveRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_component_source_ALL_backward_roles {A B : Type} (labels : LabelIso A B)
    (a : A) (b : B) (coordinate : labels.forward a=b) : a=labels.backward b :=
  (labels.left_inverse a).symm.trans (congrArg labels.backward coordinate)

theorem selfcore_M_pin_ENTIRE_role_HEq {Q : Type} (vertices : FiniteListing Q)
    (h₁ h₂ c₁ c₂ r₁ r₂ : Q) (headers : h₁=h₂) (children : c₁=c₂) (returns : r₁=r₂)
    (firstChild : c₁≠h₁) (secondChild : c₂≠h₂) (firstReturn : h₁≠r₁) (secondReturn : h₂≠r₂)
    (firstNotChild : r₁≠c₁) (secondNotChild : r₂≠c₂) :
    HEq (selfcoreMSourcePinnedFinLabels vertices h₁ c₁ r₁ firstChild firstReturn firstNotChild)
      (selfcoreMSourcePinnedFinLabels vertices h₂ c₂ r₂ secondChild secondReturn secondNotChild) := by
  cases headers
  cases children
  cases returns
  rfl

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2))
  (choice : selfcoreLiteralNativeChainChoice level remaining state)

noncomputable def selfcoreLiteralActualMarkedReturnState : MarkedStrongState :=
  selfcoreMarkedReturnState (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices
    (selfcoreLiteralNativeChainAdvance level remaining state choice).point
    (selfcoreLiteralNativeChainAdvance level remaining state choice).returned
    (fun a => a=(selfcoreLiteralNativeChainAdvance level remaining state choice).mark)

theorem selfcore_actual_marked_M_header_source_coordinate :
    (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward
      (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
        (selfcoreLiteralActualMarkedReturnState level remaining state choice).header)=⟨0,by omega⟩ := by
  change selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point
    (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point)=⟨0,by omega⟩
  have entry := selfcore_literal_actual_return_source_ENTIRE_entry_coordinates level remaining state choice (⟨0,by omega⟩ : Fin (level.size+3))
  rw [selfcore_literal_actual_return_source_header_coordinate] at entry
  exact entry

theorem selfcore_actual_marked_M_child_source_coordinate :
    (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward
      (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
        (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark))=⟨1,by omega⟩ := rfl

theorem selfcore_actual_marked_M_return_source_coordinate :
    (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward
      (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) none)=⟨2,by omega⟩ := rfl

theorem selfcore_actual_marked_M_ENTIRE_source_roles :
    markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
      (selfcoreLiteralActualMarkedReturnState level remaining state choice).header=
      (selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨0,by omega⟩ ∧
    markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark)=
      (selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨1,by omega⟩ ∧
    markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) none=
      (selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨2,by omega⟩ := by
  exact ⟨selfcore_component_source_ALL_backward_roles _ _ _ (selfcore_actual_marked_M_header_source_coordinate level remaining state choice),
    selfcore_component_source_ALL_backward_roles _ _ _ (selfcore_actual_marked_M_child_source_coordinate level remaining state choice),
    selfcore_component_source_ALL_backward_roles _ _ _ (selfcore_actual_marked_M_return_source_coordinate level remaining state choice)⟩

theorem selfcore_actual_marked_M_ALL_role_distinctness :
    markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark)≠
      markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
        (selfcoreLiteralActualMarkedReturnState level remaining state choice).header ∧
    markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
      (selfcoreLiteralActualMarkedReturnState level remaining state choice).header≠
      markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) none ∧
    markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) none≠
      markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
        (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark) := by
  have roles := selfcore_actual_marked_M_ENTIRE_source_roles level remaining state choice
  rw [roles.1,roles.2.1,roles.2.2]
  constructor
  · intro same
    have values := congrArg (fun a => ((selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward a).val) same
    simp only [LabelIso.right_inverse] at values
    change 1=0 at values
    omega
  · constructor
    · intro same
      have values := congrArg (fun a => ((selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward a).val) same
      simp only [LabelIso.right_inverse] at values
      change 0=2 at values
      omega
    · intro same
      have values := congrArg (fun a => ((selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward a).val) same
      simp only [LabelIso.right_inverse] at values
      change 2=1 at values
      omega

noncomputable def selfcoreActualMarkedMSourcePin :=
  selfcoreMSourcePinnedFinLabels (markedLevelVertices (selfcoreLiteralActualMarkedReturnState level remaining state choice))
    (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
      (selfcoreLiteralActualMarkedReturnState level remaining state choice).header)
    (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark))
    (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) none)
    (selfcore_actual_marked_M_ALL_role_distinctness level remaining state choice).1
    (selfcore_actual_marked_M_ALL_role_distinctness level remaining state choice).2.1
    (selfcore_actual_marked_M_ALL_role_distinctness level remaining state choice).2.2

theorem selfcore_actual_marked_M_ENTIRE_original_source_pin :
    HEq (selfcoreActualMarkedMSourcePin level remaining state choice)
      (selfcoreLiteralActualCanonicalMPin level remaining state choice) := by
  have roles := selfcore_actual_marked_M_ENTIRE_source_roles level remaining state choice
  have different := selfcore_actual_marked_M_ALL_role_distinctness level remaining state choice
  have childDifferent : (selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨1,by omega⟩≠
      (selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨0,by omega⟩ := by
    rw [← roles.2.1,← roles.1]
    exact different.1
  have returnDifferent : (selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨0,by omega⟩≠
      (selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨2,by omega⟩ := by
    rw [← roles.1,← roles.2.2]
    exact different.2.1
  have returnNotChild : (selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨2,by omega⟩≠
      (selfcoreLiteralActualComponentSourceLabels level remaining state choice).backward ⟨1,by omega⟩ := by
    rw [← roles.2.2,← roles.2.1]
    exact different.2.2
  exact selfcore_M_pin_ENTIRE_role_HEq
    (markedLevelVertices (selfcoreLiteralActualMarkedReturnState level remaining state choice)) _ _ _ _ _ _
    roles.1 roles.2.1 roles.2.2 different.1 childDifferent different.2.1 returnDifferent different.2.2 returnNotChild

end
end ReducibleFlow.Formal

