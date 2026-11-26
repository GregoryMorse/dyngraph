module
public import DegreeEndpointFivePlacementComposition

@[expose] public section

/-! Exact CI unit shift on ALL numeric profiles. The existing whole
one-unit cycle selection supplies its unique support, multiplicity and
actual remainder. Full proved CI associativity then moves the unit factor. -/
namespace ReducibleFlow.Formal

noncomputable def fixedRootSingletonContent (profile : NumericCycleProfile) : Int := by
  classical
  exact if profile.multiplicity = unitPoolNumericProfile.multiplicity then 1 else 0

theorem fixed_root_singleton_content_inventory_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    fixedRootSingletonContent first = fixedRootSingletonContent second := by
  unfold fixedRootSingletonContent
  rw [same]

theorem fixed_root_singleton_ci_whole_shift (value : NumericCycleProfile → Int)
    (invariant : ∀ a b, a.multiplicity = b.multiplicity → value a = value b) (profile : NumericCycleProfile) :
    endpointCiProfileProduct fixedRootSingletonContent value profile = fixedRootShiftedContent value profile := by
  classical
  unfold endpointCiProfileProduct endpointProfileSelectionSum
  by_cases present : 0 < profile.multiplicity 1
  · let unit := fixedRootUnitSelection profile present
    have terms : ∀ vector : NumericCycleSelectionVector profile,
        numericCycleSelectionBinomial profile vector *
          (fixedRootSingletonContent (numericCycleSelectedProfile profile vector) * value (numericCycleRemainderProfile profile vector)) =
        if vector = unit then fixedRootShiftedContent value profile else 0 := by
      intro vector
      by_cases same : vector = unit
      · subst vector
        rw [ite_eq_left rfl]
        unfold fixedRootSingletonContent
        rw [ite_eq_left (fixed_root_unit_selection_inventory profile present), Int.one_mul,
          fixed_root_unit_selection_binomial profile present,
          invariant _ _ (fixed_root_unit_selection_remainder profile present)]
        rfl
      · have notUnit : (numericCycleSelectedProfile profile vector).multiplicity ≠ unitPoolNumericProfile.multiplicity :=
          fun inventory => same (endpoint_selected_profile_vector_injective profile vector unit
            (inventory.trans (fixed_root_unit_selection_inventory profile present).symm))
        rw [ite_eq_right same, fixedRootSingletonContent, ite_eq_right notUnit, Int.zero_mul, Int.mul_zero]
    exact (congrArg List.sum (List.map_congr_left (l := (numericCycleSelectionVectorListing profile).elements)
      (fun vector _ => terms vector))).trans
      (sum_map_single_integer (numericCycleSelectionVectorListing profile).nodup unit
        ((numericCycleSelectionVectorListing profile).complete unit) _)
  · have absent : profile.multiplicity 1 = 0 := by omega
    have terms : ∀ vector : NumericCycleSelectionVector profile,
        numericCycleSelectionBinomial profile vector *
          (fixedRootSingletonContent (numericCycleSelectedProfile profile vector) * value (numericCycleRemainderProfile profile vector)) = 0 := by
      intro vector
      have notUnit : (numericCycleSelectedProfile profile vector).multiplicity ≠ unitPoolNumericProfile.multiplicity := by
        intro inventory
        have selected := numeric_cycle_selection_multiplicity_bound profile vector 1
        have one := congrFun inventory 1
        change numericCycleSelectionMultiplicity profile vector 1 = 1 at one
        rw [absent, one] at selected
        omega
      rw [fixedRootSingletonContent, ite_eq_right notUnit, Int.zero_mul, Int.mul_zero]
    rw [congrArg List.sum (List.map_congr_left (l := (numericCycleSelectionVectorListing profile).elements)
      (fun vector _ => terms vector)), sum_map_zero_integer, fixed_root_shifted_content_absent_zero value profile absent]

theorem fixed_root_ci_whole_shift_left (left right : NumericCycleProfile → Int)
    (leftInv : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInv : ∀ a b, a.multiplicity = b.multiplicity → right a = right b) (profile : NumericCycleProfile) :
    endpointCiProfileProduct (fixedRootShiftedContent left) right profile =
      fixedRootShiftedContent (endpointCiProfileProduct left right) profile := by
  have first : endpointCiProfileProduct fixedRootSingletonContent left = fixedRootShiftedContent left :=
    funext (fixed_root_singleton_ci_whole_shift left leftInv)
  have associated := endpoint_ci_whole_profile_associativity fixedRootSingletonContent left right
    fixed_root_singleton_content_inventory_invariant leftInv rightInv profile
  rw [first] at associated
  exact associated.trans (fixed_root_singleton_ci_whole_shift _
    (endpoint_ci_profile_product_inventory_invariant left right leftInv rightInv) profile)

theorem fixed_root_ci_whole_shift_right (left right : NumericCycleProfile → Int)
    (leftInv : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInv : ∀ a b, a.multiplicity = b.multiplicity → right a = right b) (profile : NumericCycleProfile) :
    endpointCiProfileProduct left (fixedRootShiftedContent right) profile =
      fixedRootShiftedContent (endpointCiProfileProduct left right) profile := by
  have exchanged : endpointCiProfileProduct right left = endpointCiProfileProduct left right :=
    funext (endpoint_ci_profile_product_commutative right left rightInv leftInv)
  rw [endpoint_ci_profile_product_commutative left (fixedRootShiftedContent right) leftInv
    (fixed_root_shifted_content_inventory_invariant right rightInv),
    fixed_root_ci_whole_shift_left right left rightInv leftInv, exchanged]

theorem fixed_root_twice_shift_content (value : NumericCycleProfile → Int) (profile : NumericCycleProfile) :
    fixedRootShiftedContent (fixedRootShiftedContent value) profile = fixedTwoRootShiftedContent value profile := by
  change (profile.multiplicity 1 : Int) * ((profile.multiplicity 1 - 1 : Nat) *
    value (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit profile))) =
      (profile.multiplicity 1 * (profile.multiplicity 1 - 1) : Nat) *
        value (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit profile))
  rw [Int.natCast_mul, Int.mul_assoc]

theorem fixed_two_root_content_inventory_invariant (value : NumericCycleProfile → Int)
    (invariant : ∀ a b, a.multiplicity = b.multiplicity → value a = value b)
    (first second : NumericCycleProfile) (same : first.multiplicity = second.multiplicity) :
    fixedTwoRootShiftedContent value first = fixedTwoRootShiftedContent value second := by
  rw [← fixed_root_twice_shift_content, ← fixed_root_twice_shift_content]
  exact fixed_root_shifted_content_inventory_invariant _ (fixed_root_shifted_content_inventory_invariant value invariant) first second same

theorem fixed_root_ci_whole_shift_both (left right : NumericCycleProfile → Int)
    (leftInv : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInv : ∀ a b, a.multiplicity = b.multiplicity → right a = right b) (profile : NumericCycleProfile) :
    endpointCiProfileProduct (fixedRootShiftedContent left) (fixedRootShiftedContent right) profile =
      fixedTwoRootShiftedContent (endpointCiProfileProduct left right) profile := by
  rw [fixed_root_ci_whole_shift_left left (fixedRootShiftedContent right) leftInv
    (fixed_root_shifted_content_inventory_invariant right rightInv)]
  have second : endpointCiProfileProduct left (fixedRootShiftedContent right) =
      fixedRootShiftedContent (endpointCiProfileProduct left right) :=
    funext (fixed_root_ci_whole_shift_right left right leftInv rightInv)
  rw [second, fixed_root_twice_shift_content]

theorem fixed_two_root_ci_whole_shift_left (left right : NumericCycleProfile → Int)
    (leftInv : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInv : ∀ a b, a.multiplicity = b.multiplicity → right a = right b) (profile : NumericCycleProfile) :
    endpointCiProfileProduct (fixedTwoRootShiftedContent left) right profile =
      fixedTwoRootShiftedContent (endpointCiProfileProduct left right) profile := by
  have twice : fixedTwoRootShiftedContent left = fixedRootShiftedContent (fixedRootShiftedContent left) :=
    funext (fun p => (fixed_root_twice_shift_content left p).symm)
  rw [twice]
  rw [fixed_root_ci_whole_shift_left (fixedRootShiftedContent left) right
    (fixed_root_shifted_content_inventory_invariant left leftInv) rightInv]
  have first : endpointCiProfileProduct (fixedRootShiftedContent left) right =
      fixedRootShiftedContent (endpointCiProfileProduct left right) :=
    funext (fixed_root_ci_whole_shift_left left right leftInv rightInv)
  rw [first, fixed_root_twice_shift_content]

theorem fixed_root_shifted_profile_unit_singleton (profile : NumericCycleProfile) :
    fixedRootShiftedContent endpointProfileUnit profile = fixedRootSingletonContent profile :=
  (fixed_root_singleton_ci_whole_shift endpointProfileUnit endpoint_profile_unit_inventory_invariant profile).symm.trans
    (endpoint_ci_whole_profile_right_unit fixedRootSingletonContent fixed_root_singleton_content_inventory_invariant profile)

end ReducibleFlow.Formal

