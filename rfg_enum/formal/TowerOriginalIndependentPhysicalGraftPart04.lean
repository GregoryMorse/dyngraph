module
public import SelfcoreWholeOriginalTerminalListingRecovery
public import NumericMultinomialWeights
public import LevelReturnShooterCoordinates
public import LevelNamedReturnCoordinateTables
public import FiniteWeightedObservationExt
public import LevelReducedReturnNativeTables
public import TowerOriginalIndependentPhysicalGraftPart03
import all TowerOriginalIndependentPhysicalGraftPart03

@[expose] public section

/-! FR465: ENTIRE original graph and all-fuel native census over ALL distinct
numeric physical profiles, with both naming divisions and reference independence.
Returned-node routed recurrence and SOURCE/cache/PROGRAM remain open. -/

set_option autoImplicit false

namespace ReducibleFlow.Formal
open Classical

section ActualWDimensionCensus
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)

include different unmarked in
/-- Exact divisibility holds separately for EVERY actual sigma/J/sing group,
    after ALL ordered children, FULL keys and FULL signatures are accumulated. -/
theorem marked_tower_original_ENTIRE_numeric_W_dimension_group_scaled
    (sigma j sing depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedNumericDimensionNumerator
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing (depth+1) hist=
    ((markedTowerReturnedArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
      (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
        markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist else 0)).sum * Factorial j := by
  have grouped := fr489_invariant_group_numerators (decide (marks header))
    (plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length)
    (marks := (markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (MarkedTowerReturnedNumericDimensionSelect sigma j sing)
    (fr489_dimension_invariant (decide (marks header)) sigma j sing) (depth+1) hist
  refine grouped.trans ?_
  have weights : ∀ profile : MarkedTowerReturnedArithmeticProfiles
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)),
      (if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
        markedTowerReturnedNumericFULLSignatureProfileNumerator profile (depth+1) hist else 0)=
      (if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
        markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist else 0)*Factorial j := by
    intro profile
    by_cases selected : MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property)
    · rw [ite_eq_left selected,ite_eq_left selected,
        marked_tower_original_ENTIRE_numeric_FULL_signature_profile_exact_J_divisibility
          vertices header fresh marks different unmarked]
      have arity : markedTowerReturnedNumericProfileChildArity profile=j := selected.2.1
      rw [arity]
    · rw [ite_eq_right selected,ite_eq_right selected,Nat.zero_mul]
  exact (congrArg List.sum (List.map_congr_left (fun profile _ => weights profile))).trans
    (sum_map_mul_right_nat _ (Factorial j) _)

include different unmarked in
theorem marked_tower_original_ENTIRE_numeric_W_dimension_group_exact_division
    (sigma j sing depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedNumericDimensionNumerator
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing (depth+1) hist / Factorial j=
    ((markedTowerReturnedArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
      (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
        markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist else 0)).sum := by
  rw [marked_tower_original_ENTIRE_numeric_W_dimension_group_scaled
    vertices header fresh marks different unmarked,Nat.mul_div_cancel _ (factorial_positive _)]

end ActualWDimensionCensus

noncomputable def markedTowerReturnedNumericWOrderedRowNumerator
    (plain marks sigma j sing depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) j).map (fun rows =>
    markedTowerReturnedNumericRawFULLSignatureTerm plain marks (sing,sigma,rows) depth hist)).sum

/-- Numeric W census with literal sigma/J/sing groups and the complete ordered
    child-row stock; division occurs after all rows/keys/signatures in that group. -/
noncomputable def markedTowerReturnedNumericGroupedWCensus
    (plain marks depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((List.range (marks+1)).map (fun sigma =>
    ((List.range (plain+marks+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        markedTowerReturnedNumericWOrderedRowNumerator plain marks sigma j sing depth hist / Factorial j)).sum)).sum)).sum

public theorem fr489_selected_weight {A : Type} (rows : List A) (P : A → Prop)
    (weight : {a // P a} → Nat) :
    ((subtypeVertices P rows).map weight).sum=
      (rows.map (fun a => if h : P a then weight ⟨a,h⟩ else 0)).sum := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    by_cases hit : P a
    · simpa only [subtypeVertices,List.filterMap_cons,dite_eq_left hit,List.map_cons,List.sum_cons] using
        congrArg (fun total => weight ⟨a,hit⟩+total) ih
    · simpa only [subtypeVertices,List.filterMap_cons,dite_eq_right hit,List.map_cons,List.sum_cons,Nat.zero_add] using ih

public theorem fr489_dimension_raw_sum (plain marks sigma j sing depth : Nat) (hist : Fin depth → Nat) :
    markedTowerReturnedNumericDimensionNumerator plain marks sigma j sing depth hist=
      ((markedTowerReturnedArithmeticLoopCandidates plain marks).map (fun code =>
        if code.2.1=sigma ∧ code.2.2.length=j ∧ code.1=sing then
          markedTowerReturnedNumericRawFULLSignatureTerm plain marks code depth hist else 0)).sum := by
  unfold markedTowerReturnedNumericDimensionNumerator
  simp only [markedTowerReturnedArithmeticLoopListing,List.map_map]
  have selected := fr489_selected_weight (markedTowerReturnedArithmeticLoopCandidates plain marks)
    (MarkedTowerReturnedArithmeticLoopCandidateValid plain marks)
    (fun raw => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (markedTowerReturnedArithmeticLoopFromRaw raw) then
      markedTowerReturnedNumericPositiveFULLSignatureTerm (markedTowerReturnedArithmeticLoopFromRaw raw) depth hist else 0)
  refine selected.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid plain marks code
  · simp only [dite_eq_left valid,markedTowerReturnedNumericRawFULLSignatureTerm,
      MarkedTowerReturnedNumericDimensionSelect,markedTowerReturnedArithmeticLoopFromRaw]
    exact ite_cond_congr rfl
  · simp only [dite_eq_right valid,markedTowerReturnedNumericRawFULLSignatureTerm]
    simp only [ite_self]

public theorem fr489_range_single (bound target : Nat) (within : target<bound) (weight : Nat) :
    ((List.range bound).map (fun a => if a=target then weight else 0)).sum=weight :=
  sum_map_single_weight List.nodup_range target (List.mem_range.mpr within) weight

theorem marked_tower_returned_ENTIRE_numeric_W_dimension_literal_ordered_rows
    (plain marks sigma j sing depth : Nat) (hist : Fin depth → Nat)
    (sigmaBound : sigma<marks+1) (arityBound : j<plain+marks+1) (singBound : sing<plain+1) :
    markedTowerReturnedNumericDimensionNumerator plain marks sigma j sing depth hist=
      markedTowerReturnedNumericWOrderedRowNumerator plain marks sigma j sing depth hist := by
  rw [fr489_dimension_raw_sum]
  simp only [markedTowerReturnedArithmeticLoopCandidates,flat_map_weight_sum,List.map_map,Function.comp_def]
  have rows : ∀ s σ a,
      ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) a).map (fun word =>
        if σ=sigma ∧ word.length=j ∧ s=sing then
          markedTowerReturnedNumericRawFULLSignatureTerm plain marks (s,σ,word) depth hist else 0)).sum=
      if s=sing then if σ=sigma then if a=j then
        markedTowerReturnedNumericWOrderedRowNumerator plain marks sigma j sing depth hist else 0 else 0 else 0 := by
    intro s σ a
    by_cases hs : s=sing
    · subst s
      by_cases hσ : σ=sigma
      · subst σ
        by_cases ha : a=j
        · subst a
          simp only [ite_eq_left (Eq.refl sing),ite_eq_left (Eq.refl sigma),ite_eq_left (Eq.refl j)]
          unfold markedTowerReturnedNumericWOrderedRowNumerator
          apply congrArg List.sum
          apply List.map_congr_left
          intro word member
          simp only [fixed_word_candidates_length member,eq_self,ite_true,and_true,true_and]
        · rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_right ha]
          have weights :
              ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) a).map (fun word =>
                if sigma=sigma ∧ word.length=j ∧ sing=sing then
                  markedTowerReturnedNumericRawFULLSignatureTerm plain marks (sing,sigma,word) depth hist else 0)).sum=
              ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) a).map (fun _ => (0 : Nat))).sum := by
            apply congrArg List.sum
            apply List.map_congr_left
            intro word member
            exact ite_eq_right (fun hit => ha ((fixed_word_candidates_length member).symm.trans hit.2.1))
          exact weights.trans (sum_map_zero_weights _)
      · rw [ite_eq_left rfl,ite_eq_right hσ]
        exact (congrArg List.sum (List.map_congr_left (fun _ _ =>
          ite_eq_right (fun hit => hσ hit.1)))).trans (sum_map_zero_weights _)
    · rw [ite_eq_right hs]
      exact (congrArg List.sum (List.map_congr_left (fun _ _ =>
        ite_eq_right (fun hit => hs hit.2.2)))).trans (sum_map_zero_weights _)
  have outer : ∀ s,
      ((List.range (marks+1)).map (fun σ =>
        ((List.range (plain+marks+1)).map (fun a =>
          ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) a).map (fun word =>
            if σ=sigma ∧ word.length=j ∧ s=sing then
              markedTowerReturnedNumericRawFULLSignatureTerm plain marks (s,σ,word) depth hist else 0)).sum)).sum)).sum=
      if s=sing then markedTowerReturnedNumericWOrderedRowNumerator plain marks sigma j sing depth hist else 0 := by
    intro s
    simp only [rows]
    by_cases hs : s=sing
    · simp only [ite_eq_left hs]
      have inner : ∀ σ,
          ((List.range (plain+marks+1)).map (fun a => if σ=sigma then if a=j then
            markedTowerReturnedNumericWOrderedRowNumerator plain marks sigma j sing depth hist else 0 else 0)).sum=
          if σ=sigma then markedTowerReturnedNumericWOrderedRowNumerator plain marks sigma j sing depth hist else 0 := by
        intro σ
        by_cases hit : σ=sigma
        · simp only [ite_eq_left hit]
          exact fr489_range_single _ _ arityBound _
        · simp only [ite_eq_right hit]
          exact sum_map_zero_weights _
      simp only [inner]
      exact fr489_range_single _ _ sigmaBound _
    · simp only [ite_eq_right hs]
      simp only [sum_map_zero_weights]
  simp only [outer]
  exact fr489_range_single _ _ singBound _

public theorem fr489_bounded_group_nat {A : Type} (rows : List A)
    (bound : Nat) (tag : A → Nat) (within : ∀ a ∈ rows,tag a<bound) (weight : A → Nat) :
    (rows.map weight).sum=((List.range bound).map (fun b =>
      (rows.map (fun a => if tag a=b then weight a else 0)).sum)).sum := by
  have points : ∀ a ∈ rows,weight a=((List.range bound).map (fun b => if tag a=b then weight a else 0)).sum := by
    intro a member
    have guards : (fun b => if tag a=b then weight a else 0)=(fun b => if b=tag a then weight a else 0) := by
      funext b
      exact ite_cond_congr (propext eq_comm)
    rw [guards]
    exact (fr489_range_single bound (tag a) (within a member) (weight a)).symm
  exact (congrArg List.sum (List.map_congr_left points)).trans (sum_map_exchange rows (List.range bound) _)

section ActualGroupedWCensus
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)

include different unmarked in
theorem marked_tower_original_ENTIRE_numeric_ALL_profiles_grouped_W
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    ((markedTowerReturnedArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
      (fun profile => markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist)).sum=
    markedTowerReturnedNumericGroupedWCensus
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (depth+1) hist := by
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  let profiles := (markedTowerReturnedArithmeticProfilesListing plain proper (decide (marks header))).elements
  let weight := fun profile : MarkedTowerReturnedArithmeticProfiles plain proper (decide (marks header)) =>
    markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist
  have bounds : ∀ profile ∈ profiles,
      (Classical.choose profile.property).sigma<proper+1 ∧
      (Classical.choose profile.property).children.length<plain+proper+1 ∧
      (Classical.choose profile.property).sing<plain+1 := by
    intro profile _
    have bounded := marked_tower_returned_ENTIRE_arithmetic_loop_bounds (Classical.choose profile.property)
    exact ⟨by omega,by omega,by omega⟩
  have first := fr489_bounded_group_nat profiles (proper+1)
    (fun profile => (Classical.choose profile.property).sigma)
    (fun profile member => (bounds profile member).1) weight
  refine first.trans ?_
  unfold markedTowerReturnedNumericGroupedWCensus
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  have second := fr489_bounded_group_nat profiles (plain+proper+1)
    (fun profile => (Classical.choose profile.property).children.length)
    (fun profile member => (bounds profile member).2.1)
    (fun profile => if (Classical.choose profile.property).sigma=sigma then weight profile else 0)
  refine second.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro j jMember
  have third := fr489_bounded_group_nat profiles (plain+1)
    (fun profile => (Classical.choose profile.property).sing)
    (fun profile member => (bounds profile member).2.2)
    (fun profile => if (Classical.choose profile.property).children.length=j then
      if (Classical.choose profile.property).sigma=sigma then weight profile else 0 else 0)
  refine (Eq.trans ?_ third).trans ?_
  · apply congrArg List.sum
    apply List.map_congr_left
    intro profile _
    exact ite_cond_congr rfl
  · apply congrArg List.sum
    apply List.map_congr_left
    intro sing singMember
    have guards :
        (profiles.map (fun profile => if (Classical.choose profile.property).sing=sing then
          if (Classical.choose profile.property).children.length=j then
            if (Classical.choose profile.property).sigma=sigma then weight profile else 0 else 0 else 0)).sum=
        (profiles.map (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
          weight profile else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro profile _
      by_cases hs : (Classical.choose profile.property).sing=sing <;>
        by_cases hj : (Classical.choose profile.property).children.length=j <;>
        by_cases hσ : (Classical.choose profile.property).sigma=sigma <;>
        simp only [MarkedTowerReturnedNumericDimensionSelect,hs,hj,hσ,ite_true,ite_false,and_true,true_and,and_false,false_and]
    have exactGroup := marked_tower_original_ENTIRE_numeric_W_dimension_group_exact_division
      vertices header fresh marks different unmarked sigma j sing depth hist
    have rows := marked_tower_returned_ENTIRE_numeric_W_dimension_literal_ordered_rows
      plain proper sigma j sing (depth+1) hist (List.mem_range.mp sigmaMember)
        (List.mem_range.mp jMember) (List.mem_range.mp singMember)
    exact guards.trans (exactGroup.symm.trans (congrArg (fun total => total/Factorial j) rows))

include different unmarked in
theorem marked_tower_original_ENTIRE_grouped_W_SOURCE_both_inverses_and_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let labels := markedTowerOriginalFullSignatureALLProfilesSourceLabels vertices header marks fresh depth hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      markedTowerReturnedNumericGroupedWCensus
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (depth+1) hist ∧
    finiteCardinality ⟨markedTowerOriginalFullSignatureALLProfilesSourceListing vertices header marks fresh depth hist⟩=
      markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist := by
  have previous := marked_tower_original_ENTIRE_ALL_numeric_FULL_key_signatures_SOURCE_both_inverses_and_census
    vertices header fresh marks different unmarked depth hist
  exact ⟨previous.1,previous.2.1,previous.2.2.1.trans
    (marked_tower_original_ENTIRE_numeric_ALL_profiles_grouped_W
      vertices header fresh marks different unmarked depth hist),previous.2.2.2⟩

include different unmarked in
/-- Each literal ordered-row group has the same exact divisibility as its
    ENTIRE original graph profile stock, with no termwise division premise. -/
theorem marked_tower_original_ENTIRE_numeric_W_literal_row_group_scaled
    (sigma j sing depth : Nat) (hist : Fin (depth+1) → Nat)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length+1) :
    markedTowerReturnedNumericWOrderedRowNumerator
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing (depth+1) hist=
    ((markedTowerReturnedArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
      (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
        markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist else 0)).sum * Factorial j :=
  (marked_tower_returned_ENTIRE_numeric_W_dimension_literal_ordered_rows _ _ _ _ _ _ hist
    sigmaBound arityBound singBound).symm.trans
    (marked_tower_original_ENTIRE_numeric_W_dimension_group_scaled vertices header fresh marks different unmarked sigma j sing depth hist)

end ActualGroupedWCensus

public theorem fr489_positive_marks_length (rows : List MarkedTowerNumericChildRow)
    (positive : ∀ row ∈ rows,0<row.2.1) : rows.length≤(rows.map (fun row => row.2.1)).sum := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons row rows ih =>
    have head := positive row List.mem_cons_self
    have tail := ih (fun other member => positive other (List.mem_cons_of_mem row member))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

public theorem fr489_large_arity_term_zero {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (large : marks<loop.children.length)
    (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerReturnedNumericPositiveFULLSignatureTerm loop depth hist=0 := by
  unfold markedTowerReturnedNumericPositiveFULLSignatureTerm
  apply ite_eq_right
  intro positive
  have length := fr489_positive_marks_length loop.children positive
  have total := loop.markTotal
  omega

/-- The production marked-child arity restriction is derived from the actual
    independent marked fat-cell rows; no admitted alphabet condition is added. -/
theorem marked_tower_returned_ENTIRE_numeric_W_large_arity_ordered_rows_zero
    (plain marks sigma j sing depth : Nat) (hist : Fin depth → Nat) (large : marks<j) :
    markedTowerReturnedNumericWOrderedRowNumerator plain marks sigma j sing depth hist=0 := by
  unfold markedTowerReturnedNumericWOrderedRowNumerator
  have weights :
      ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) j).map (fun rows =>
        markedTowerReturnedNumericRawFULLSignatureTerm plain marks (sing,sigma,rows) depth hist)).sum=
      ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) j).map (fun _ => (0 : Nat))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows member
    unfold markedTowerReturnedNumericRawFULLSignatureTerm
    by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid plain marks (sing,sigma,rows)
    · rw [dite_eq_left valid]
      exact fr489_large_arity_term_zero (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩)
        (by change marks<rows.length; rw [fixed_word_candidates_length member]; exact large) depth hist
    · rw [dite_eq_right valid]
  exact weights.trans (sum_map_zero_weights _)

/-- The W group census uses the actual proper-mark bound for J. -/
noncomputable def markedTowerReturnedNumericMarkedJGroupedWCensus
    (plain marks depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((List.range (marks+1)).map (fun sigma =>
    ((List.range (marks+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        markedTowerReturnedNumericWOrderedRowNumerator plain marks sigma j sing depth hist / Factorial j)).sum)).sum)).sum

public theorem fr489_range_sum_zero_tail (first second : Nat) (within : first≤second) (weight : Nat → Nat)
    (zero : ∀ a,first≤a → weight a=0) :
    ((List.range second).map weight).sum=((List.range first).map weight).sum := by
  have extend : ∀ delta,((List.range (first+delta)).map weight).sum=((List.range first).map weight).sum := by
    intro delta
    induction delta with
    | zero => rfl
    | succ delta ih =>
      rw [Nat.add_succ,List.range_succ,List.map_append,List.sum_append]
      simp only [List.map_singleton,List.sum_cons,List.sum_nil,zero (first+delta) (by omega),Nat.add_zero,ih]
  have length : second=first+(second-first) := by omega
  rw [length]
  exact extend _

theorem marked_tower_returned_ENTIRE_numeric_W_marked_J_range
    (plain marks depth : Nat) (hist : Fin depth → Nat) :
    markedTowerReturnedNumericGroupedWCensus plain marks depth hist=
      markedTowerReturnedNumericMarkedJGroupedWCensus plain marks depth hist := by
  unfold markedTowerReturnedNumericGroupedWCensus markedTowerReturnedNumericMarkedJGroupedWCensus
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma _
  apply fr489_range_sum_zero_tail (marks+1) (plain+marks+1) (by omega)
  intro j large
  have weights :
      ((List.range (plain+1)).map (fun sing =>
        markedTowerReturnedNumericWOrderedRowNumerator plain marks sigma j sing depth hist / Factorial j)).sum=
      ((List.range (plain+1)).map (fun _ => (0 : Nat))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro sing _
    rw [marked_tower_returned_ENTIRE_numeric_W_large_arity_ordered_rows_zero
      plain marks sigma j sing depth hist (by omega),Nat.zero_div]
  exact weights.trans (sum_map_zero_weights _)

theorem marked_tower_original_ENTIRE_marked_J_grouped_W_SOURCE_both_inverses_and_census
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let labels := markedTowerOriginalFullSignatureALLProfilesSourceLabels vertices header marks fresh depth hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      markedTowerReturnedNumericMarkedJGroupedWCensus
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (depth+1) hist ∧
    finiteCardinality ⟨markedTowerOriginalFullSignatureALLProfilesSourceListing vertices header marks fresh depth hist⟩=
      markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist := by
  have previous := marked_tower_original_ENTIRE_grouped_W_SOURCE_both_inverses_and_census
    vertices header fresh marks different unmarked depth hist
  exact ⟨previous.1,previous.2.1,previous.2.2.1.trans
    (marked_tower_returned_ENTIRE_numeric_W_marked_J_range _ _ _ hist),previous.2.2.2⟩

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical

public noncomputable def fr490_numeric_marked_pool_labels (proper plain : Nat) :
    LabelIso {a : Option (MarkedTowerNumericReturnedCell proper plain) //
      a≠some (markedTowerNumericReturnedCellEntry proper plain) ∧
        decide (markedTowerNumericReturnedCellMarks proper plain a)=true} (Fin proper) where
  forward := fun a => by
    obtain ⟨a,root,color⟩ := a
    have marked := of_decide_eq_true color
    cases a with
    | none => exact False.elim marked
    | some a =>
      cases a with
      | inl i => exact i
      | inr i => exact False.elim marked
  backward := fun i => by
    refine ⟨some (.inl i),?_,?_⟩
    · intro same
      have impossible : Sum.inl i=markedTowerNumericReturnedCellEntry proper plain := Option.some.inj same
      cases impossible
    · exact decide_eq_true (show markedTowerNumericReturnedCellMarks proper plain (some (.inl i)) from True.intro)
  left_inverse := fun a => by
    obtain ⟨a,root,color⟩ := a
    have marked := of_decide_eq_true color
    cases a with
    | none => exact False.elim marked
    | some a =>
      cases a with
      | inl i => rfl
      | inr i => exact False.elim marked
  right_inverse := fun _ => rfl

theorem marked_tower_numeric_returned_ENTIRE_canonical_proper_color_pool_sizes (proper plain : Nat) :
    let vertices := optionListing (markedTowerNumericReturnedCellListing proper plain)
    let header := some (markedTowerNumericReturnedCellEntry proper plain)
    let marks := markedTowerNumericReturnedCellMarks proper plain
    (markedTowerNumericProperColorPool vertices header marks true).elements.length=proper ∧
    (markedTowerNumericProperColorPool vertices header marks false).elements.length=plain+1 := by
  dsimp only
  let vertices := optionListing (markedTowerNumericReturnedCellListing proper plain)
  let header := some (markedTowerNumericReturnedCellEntry proper plain)
  let marks := markedTowerNumericReturnedCellMarks proper plain
  have selected : (markedTowerNumericProperColorPool vertices header marks true).elements.length=proper :=
    (bijection_listing_length (markedTowerNumericProperColorPool vertices header marks true) (finListing proper)
      (fr490_numeric_marked_pool_labels proper plain).forward (fr490_numeric_marked_pool_labels proper plain).backward
      (fr490_numeric_marked_pool_labels proper plain).left_inverse (fr490_numeric_marked_pool_labels proper plain).right_inverse).trans
      (fin_listing_length proper)
  have size : vertices.elements.length=proper+plain+2 := by
    have optionSize := (listing_length_independent vertices
      (optionVertexListing (markedTowerNumericReturnedCellListing proper plain))).trans
      (option_vertex_listing_length (markedTowerNumericReturnedCellListing proper plain))
    simp only [markedTowerNumericReturnedCellListing,sumListing,List.length_append,List.length_map,fin_listing_length] at optionSize
    omega
  have partition := selection_size_test_partition vertices.elements (fun a => a≠header) (fun a => decide (marks a)=true)
  have first : (fun a => ¬decide (marks a)=true ∧ a≠header)=
      (fun a => a≠header ∧ decide (marks a)=false) := by
    funext a; apply propext; cases decide (marks a) <;> simp
  have second : (fun a => decide (marks a)=true ∧ a≠header)=
      (fun a => a≠header ∧ decide (marks a)=true) := funext (fun _ => propext And.comm)
  rw [first,second,←selection_size_listing,←selection_size_listing,←selection_size_listing] at partition
  have nonroot := split_root_complement_size vertices header
  change _=(markedTowerNumericProperColorPool vertices header marks false).elements.length+
    (markedTowerNumericProperColorPool vertices header marks true).elements.length at partition
  refine ⟨selected,?_⟩
  change (markedTowerNumericProperColorPool vertices header marks false).elements.length=plain+1
  omega

/-- The independent complete W group census specializes to the genuine fixed
    pointed-cell returned graph count, retaining the physical fresh return. -/
theorem marked_tower_numeric_returned_ENTIRE_fixed_entry_marked_J_W_census
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerNumericFixedEntryReturnedSignatureCount size marks entryMarked depth hist=
      markedTowerReturnedNumericMarkedJGroupedWCensus
        (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) (depth+1) hist := by
  let proper := marks-bitValue entryMarked
  let plain := size-marks-bitValue (!entryMarked)
  have count := marked_tower_original_ENTIRE_marked_J_grouped_W_SOURCE_both_inverses_and_census
    (optionListing (markedTowerNumericReturnedCellListing proper plain))
    (some (markedTowerNumericReturnedCellEntry proper plain)) none
    (markedTowerNumericReturnedCellMarks proper plain) (by simp) (by exact not_false) depth hist
  have pools := marked_tower_numeric_returned_ENTIRE_canonical_proper_color_pool_sizes proper plain
  dsimp only at count pools
  rw [pools.1,pools.2] at count
  exact count.2.2.1

theorem marked_tower_numeric_returned_ENTIRE_mixed_entry_marked_J_W_census
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerNumericMixedEntryReturnedSignatureCount size marks entryMarked depth hist=
      if bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size then
        (if entryMarked then 1 else size-marks)*
          markedTowerReturnedNumericMarkedJGroupedWCensus
            (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) (depth+1) hist else 0 := by
  unfold markedTowerNumericMixedEntryReturnedSignatureCount
  rw [marked_tower_numeric_returned_ENTIRE_fixed_entry_marked_J_W_census]

/-- Pointing one chosen element in a binomial subset, including zero weights. -/
theorem marked_tower_numeric_W_binomial_entry_pointing (n k : Nat) :
    (n+1)*Binomial n k=Binomial (n+1) (k+1)*(k+1) := by
  by_cases bounded : k≤n
  · have first := binomial_factorial_identity n k bounded
    have second := binomial_factorial_identity (n+1) (k+1) (by omega)
    have left : ((n+1)*Binomial n k)*(Factorial k*Factorial (n-k))=(n+1)*Factorial n := by
      calc
        _=(n+1)*(Binomial n k*Factorial k*Factorial (n-k)) := by ac_rfl
        _=_ := by rw [first]
    have right : (Binomial (n+1) (k+1)*(k+1))*(Factorial k*Factorial (n-k))=(n+1)*Factorial n := by
      calc
        _=Binomial (n+1) (k+1)*Factorial (k+1)*Factorial ((n+1)-(k+1)) := by
          rw [Factorial,Nat.add_sub_add_right]; ac_rfl
        _=Factorial (n+1) := second
        _=_ := rfl
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (factorial_positive k) (factorial_positive (n-k)))
      (left.trans right.symm)
  · rw [binomial_above n k (by omega),binomial_above (n+1) (k+1) (by omega),Nat.mul_zero,Nat.zero_mul]

/-- Literal parent W choices: physical own frees, proper marks, and the
    distinguished entry in an unmarked own block. -/
def markedTowerNumericWParentLabelFactor (size marks : Nat) (entryMarked : Bool) (sigma sing : Nat) : Nat :=
  Binomial (size-marks) (sing+bitValue (!entryMarked))*
    Binomial (marks-bitValue entryMarked) sigma*(if entryMarked then 1 else sing+1)

noncomputable def markedTowerNumericWDesignatedFULLSignatureTerm (size marks : Nat) (entryMarked : Bool)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked))
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if ∀ row ∈ loop.children,0<row.2.1 then
    markedTowerNumericWParentLabelFactor size marks entryMarked loop.sigma loop.sing*
      numericSequentialMultinomial (size-marks-(loop.sing+bitValue (!entryMarked)))
        (loop.children.map (fun row => row.1-row.2.1))*
      numericSequentialMultinomial (marks-bitValue entryMarked-loop.sigma)
        (loop.children.map (fun row => row.2.1))*
      markedTowerOrderedNumericFULLKeySignatureCoefficient loop depth hist else 0

theorem marked_tower_numeric_W_ENTIRE_entry_designation_label_factor
    (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked)) :
    (if entryMarked then 1 else size-marks)*markedTowerNumericReturnedOrderedAllocationFactor loop=
      markedTowerNumericWParentLabelFactor size marks entryMarked loop.sigma loop.sing*
        numericSequentialMultinomial (size-marks-(loop.sing+bitValue (!entryMarked)))
          (loop.children.map (fun row => row.1-row.2.1))*
        numericSequentialMultinomial (marks-bitValue entryMarked-loop.sigma)
          (loop.children.map (fun row => row.2.1)) := by
  cases entryMarked with
  | false =>
    have positive : 0<size-marks := by simp only [Bool.not_false,bitValue] at validState; omega
    have free : size-marks-1+1=size-marks := by omega
    have pointed := marked_tower_numeric_W_binomial_entry_pointing (size-marks-1) loop.sing
    rw [free] at pointed
    unfold markedTowerNumericReturnedOrderedAllocationFactor markedTowerNumericWParentLabelFactor
    simp only [Bool.not_false,bitValue,Bool.false_eq_true,ite_false,Nat.sub_zero,free]
    calc
      _=((size-marks)*Binomial (size-marks-1) loop.sing)*
        Binomial marks loop.sigma*
        numericSequentialMultinomial (size-marks-(loop.sing+1)) (loop.children.map (fun row => row.1-row.2.1))*
        numericSequentialMultinomial (marks-loop.sigma) (loop.children.map (fun row => row.2.1)) := by ac_rfl
      _=_ := by rw [pointed]; ac_rfl
  | true =>
    unfold markedTowerNumericReturnedOrderedAllocationFactor markedTowerNumericWParentLabelFactor
    simp only [Bool.not_true,bitValue,ite_true,Nat.sub_zero,Nat.one_mul,Nat.mul_one,Nat.add_zero,
      Nat.add_sub_cancel,Nat.add_sub_add_right]
    ac_rfl

theorem marked_tower_numeric_W_ENTIRE_entry_designation_FULL_term
    (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked))
    (depth : Nat) (hist : Fin depth → Nat) :
    (if entryMarked then 1 else size-marks)*markedTowerReturnedNumericPositiveFULLSignatureTerm loop depth hist=
      markedTowerNumericWDesignatedFULLSignatureTerm size marks entryMarked loop depth hist := by
  unfold markedTowerReturnedNumericPositiveFULLSignatureTerm markedTowerNumericWDesignatedFULLSignatureTerm
  by_cases positive : ∀ row ∈ loop.children,0<row.2.1
  · rw [ite_eq_left positive,ite_eq_left positive]
    unfold markedTowerReturnedNumericFULLKeySignatureTerm
    rw [←Nat.mul_assoc,marked_tower_numeric_W_ENTIRE_entry_designation_label_factor size marks entryMarked validState loop]
  · rw [ite_eq_right positive,ite_eq_right positive,Nat.mul_zero]


/-- Invalid bounded child rows retain their literal zero weight. -/
noncomputable def markedTowerNumericWDesignatedRawFULLSignatureTerm
    (size marks : Nat) (entryMarked : Bool) (code : Nat×Nat×List MarkedTowerNumericChildRow)
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if valid : MarkedTowerReturnedArithmeticLoopCandidateValid
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) code then
    markedTowerNumericWDesignatedFULLSignatureTerm size marks entryMarked
      (markedTowerReturnedArithmeticLoopFromRaw ⟨code,valid⟩) depth hist else 0

noncomputable def markedTowerNumericWDesignatedOrderedRowNumerator
    (size marks : Nat) (entryMarked : Bool) (sigma j sing depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked)) j).map (fun rows =>
    markedTowerNumericWDesignatedRawFULLSignatureTerm size marks entryMarked (sing,sigma,rows) depth hist)).sum

theorem marked_tower_numeric_W_ENTIRE_entry_designated_ordered_row_numerator
    (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (sigma j sing depth : Nat) (hist : Fin depth → Nat) :
    markedTowerNumericWDesignatedOrderedRowNumerator size marks entryMarked sigma j sing depth hist=
      (if entryMarked then 1 else size-marks)*markedTowerReturnedNumericWOrderedRowNumerator
        (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) sigma j sing depth hist := by
  unfold markedTowerNumericWDesignatedOrderedRowNumerator markedTowerReturnedNumericWOrderedRowNumerator
  rw [←sum_map_mul_left_nat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  unfold markedTowerNumericWDesignatedRawFULLSignatureTerm markedTowerReturnedNumericRawFULLSignatureTerm
  by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) (sing,sigma,rows)
  · rw [dite_eq_left valid,dite_eq_left valid]
    exact (marked_tower_numeric_W_ENTIRE_entry_designation_FULL_term size marks entryMarked validState
      (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩) depth hist).symm
  · rw [dite_eq_right valid,dite_eq_right valid,Nat.mul_zero]

/-- A raw group cannot consume its fresh return as a nonfresh singleton. -/
theorem marked_tower_numeric_returned_ENTIRE_W_large_singleton_row_zero
    (plain marks sigma j sing depth : Nat) (hist : Fin depth → Nat) (large : plain≤sing) :
    markedTowerReturnedNumericWOrderedRowNumerator plain marks sigma j sing depth hist=0 := by
  unfold markedTowerReturnedNumericWOrderedRowNumerator
  have zero : ∀ rows : List MarkedTowerNumericChildRow,
      markedTowerReturnedNumericRawFULLSignatureTerm plain marks (sing,sigma,rows) depth hist=0 := by
    intro rows
    unfold markedTowerReturnedNumericRawFULLSignatureTerm
    apply dite_eq_right
    intro valid
    have total := valid.1
    omega
  simp only [zero]
  exact sum_map_zero_weights _

/-- Exact factorial divisibility for every valid W sigma/J group, including
    every singleton index and every original prefix/last signature. -/
theorem marked_tower_numeric_W_ENTIRE_ordered_row_exact_factorial_divisibility
    (size marks : Nat) (entryMarked : Bool) (sigma j sing depth : Nat) (hist : Fin (depth+1) → Nat)
    (sigmaBound : sigma<marks-bitValue entryMarked+1)
    (arityBound : j<marks-bitValue entryMarked+1) :
    ∃ q,markedTowerReturnedNumericWOrderedRowNumerator
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) sigma j sing (depth+1) hist=q*Factorial j := by
  let proper := marks-bitValue entryMarked
  let plain := size-marks-bitValue (!entryMarked)
  let vertices := optionListing (markedTowerNumericReturnedCellListing proper plain)
  let header := some (markedTowerNumericReturnedCellEntry proper plain)
  let marked := markedTowerNumericReturnedCellMarks proper plain
  have pools := marked_tower_numeric_returned_ENTIRE_canonical_proper_color_pool_sizes proper plain
  dsimp only at pools
  by_cases singBound : sing<plain+1+1
  · have group := marked_tower_original_ENTIRE_numeric_W_literal_row_group_scaled
      vertices header none marked (by simp) (by exact not_false) sigma j sing depth hist
      (by rw [pools.1]; exact sigmaBound)
      (by rw [pools.2,pools.1]; change j<plain+1+proper+1; change j<proper+1 at arityBound; omega)
      (by rw [pools.2]; exact singBound)
    rw [pools.1,pools.2] at group
    exact ⟨_,group⟩
  · rw [marked_tower_numeric_returned_ENTIRE_W_large_singleton_row_zero _ _ _ _ _ _ hist (by omega)]
    exact ⟨0,(Nat.zero_mul _).symm⟩

/-- Entry designation is made before the group's exact J! division. -/
theorem marked_tower_numeric_W_ENTIRE_entry_designated_group_exact_division
    (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (sigma j sing depth : Nat) (hist : Fin (depth+1) → Nat)
    (sigmaBound : sigma<marks-bitValue entryMarked+1)
    (arityBound : j<marks-bitValue entryMarked+1) :
    (if entryMarked then 1 else size-marks)*
      (markedTowerReturnedNumericWOrderedRowNumerator
        (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) sigma j sing (depth+1) hist / Factorial j)=
      markedTowerNumericWDesignatedOrderedRowNumerator size marks entryMarked sigma j sing (depth+1) hist / Factorial j := by
  rw [marked_tower_numeric_W_ENTIRE_entry_designated_ordered_row_numerator size marks entryMarked validState]
  obtain ⟨q,scaled⟩ := marked_tower_numeric_W_ENTIRE_ordered_row_exact_factorial_divisibility
    size marks entryMarked sigma j sing depth hist sigmaBound arityBound
  rw [scaled,Nat.mul_div_cancel _ (factorial_positive _),←Nat.mul_assoc,Nat.mul_div_cancel _ (factorial_positive _)]

public theorem fr490_range_sum_zero_tail (first second : Nat) (within : first≤second) (weight : Nat → Nat)
    (zero : ∀ a,first≤a → weight a=0) :
    ((List.range second).map weight).sum=((List.range first).map weight).sum := by
  have extend : ∀ delta,((List.range (first+delta)).map weight).sum=((List.range first).map weight).sum := by
    intro delta
    induction delta with
    | zero => rfl
    | succ delta ih =>
      rw [Nat.add_succ,List.range_succ,List.map_append,List.sum_append]
      simp only [List.map_singleton,List.sum_cons,List.sum_nil,zero (first+delta) (by omega),Nat.add_zero,ih]
  have length : second=first+(second-first) := by omega
  rw [length]
  exact extend _

/-- Literal W groups use size as the singleton loop bound; all omitted or added
    indices have zero weight by the actual fresh-return population. -/
theorem marked_tower_numeric_W_ENTIRE_designated_singleton_size_range
    (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (sigma j depth : Nat) (hist : Fin depth → Nat) :
    ((List.range (size-marks-bitValue (!entryMarked)+1+1)).map (fun sing =>
      markedTowerNumericWDesignatedOrderedRowNumerator size marks entryMarked sigma j sing depth hist / Factorial j)).sum=
    ((List.range size).map (fun sing =>
      markedTowerNumericWDesignatedOrderedRowNumerator size marks entryMarked sigma j sing depth hist / Factorial j)).sum := by
  let plain := size-marks-bitValue (!entryMarked)+1
  let weight := fun sing => markedTowerNumericWDesignatedOrderedRowNumerator size marks entryMarked sigma j sing depth hist / Factorial j
  have bound : plain≤size := by
    cases entryMarked <;> simp only [Bool.not_true,Bool.not_false,bitValue] at validState ⊢ <;> dsimp only [plain] <;>
      simp only [Bool.not_true,Bool.not_false,bitValue] <;> omega
  have zero : ∀ sing,plain≤sing → weight sing=0 := by
    intro sing large
    dsimp only [weight]
    rw [marked_tower_numeric_W_ENTIRE_entry_designated_ordered_row_numerator size marks entryMarked validState,
      marked_tower_numeric_returned_ENTIRE_W_large_singleton_row_zero _ _ _ _ _ _ hist large,Nat.mul_zero,Nat.zero_div]
  exact (fr490_range_sum_zero_tail plain (plain+1) (by omega) weight zero).trans
    (fr490_range_sum_zero_tail plain size bound weight zero).symm

/-- The W parent census has the actual entry designation/binomial factor inside
    each complete numerator, then J! division, and literal sigma/J/sing ranges. -/
noncomputable def markedTowerNumericEntryDesignatedWCensus
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size then
    ((List.range (marks-bitValue entryMarked+1)).map (fun sigma =>
      ((List.range (marks-bitValue entryMarked+1)).map (fun j =>
        ((List.range size).map (fun sing =>
          markedTowerNumericWDesignatedOrderedRowNumerator size marks entryMarked sigma j sing depth hist / Factorial j)).sum)).sum)).sum
  else 0

/-- Every genuine independent mixed-entry returned graph is counted by the
    complete literal W parent iteration for arbitrary size and full signature. -/
theorem marked_tower_numeric_returned_ENTIRE_mixed_entry_designated_W_census
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerNumericMixedEntryReturnedSignatureCount size marks entryMarked depth hist=
      markedTowerNumericEntryDesignatedWCensus size marks entryMarked (depth+1) hist := by
  rw [marked_tower_numeric_returned_ENTIRE_mixed_entry_marked_J_W_census]
  unfold markedTowerNumericEntryDesignatedWCensus
  by_cases validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size
  · rw [ite_eq_left validState,ite_eq_left validState]
    unfold markedTowerReturnedNumericMarkedJGroupedWCensus
    rw [←sum_map_mul_left_nat]
    apply congrArg List.sum
    apply List.map_congr_left
    intro sigma sigmaMember
    rw [←sum_map_mul_left_nat]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j jMember
    rw [←sum_map_mul_left_nat]
    have terms :
        ((List.range (size-marks-bitValue (!entryMarked)+1+1)).map (fun sing =>
          (if entryMarked then 1 else size-marks)*
            (markedTowerReturnedNumericWOrderedRowNumerator (size-marks-bitValue (!entryMarked)+1)
              (marks-bitValue entryMarked) sigma j sing (depth+1) hist / Factorial j))).sum=
        ((List.range (size-marks-bitValue (!entryMarked)+1+1)).map (fun sing =>
          markedTowerNumericWDesignatedOrderedRowNumerator size marks entryMarked sigma j sing (depth+1) hist / Factorial j)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro sing _
      exact marked_tower_numeric_W_ENTIRE_entry_designated_group_exact_division size marks entryMarked validState
        sigma j sing depth hist (List.mem_range.mp sigmaMember) (List.mem_range.mp jMember)
    exact terms.trans (marked_tower_numeric_W_ENTIRE_designated_singleton_size_range
      size marks entryMarked validState sigma j (depth+1) hist)
  · rw [ite_eq_right validState,ite_eq_right validState]


/-- The designated numerator itself remains an exact multiple of J!, rather
    than merely sharing the integer quotient with the original group. -/
theorem marked_tower_numeric_W_ENTIRE_designated_group_exact_factorial_divisibility
    (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (sigma j sing depth : Nat) (hist : Fin (depth+1) → Nat)
    (sigmaBound : sigma<marks-bitValue entryMarked+1)
    (arityBound : j<marks-bitValue entryMarked+1) :
    ∃ q,markedTowerNumericWDesignatedOrderedRowNumerator size marks entryMarked sigma j sing (depth+1) hist=q*Factorial j := by
  obtain ⟨q,scaled⟩ := marked_tower_numeric_W_ENTIRE_ordered_row_exact_factorial_divisibility
    size marks entryMarked sigma j sing depth hist sigmaBound arityBound
  rw [marked_tower_numeric_W_ENTIRE_entry_designated_ordered_row_numerator size marks entryMarked validState,scaled]
  exact ⟨(if entryMarked then 1 else size-marks)*q,(Nat.mul_assoc _ _ _).symm⟩

/-- BOTH independent original mixed-entry/numeric-stock maps and BOTH protected
    pointed original/SOURCE maps join the literal entry-designated W census.
    All physical labels, original graph predicates and full signatures persist. -/
theorem marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_W_census
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let mixed := markedTowerOriginalMixedEntrySignatureLabels vertices entry marks depth hist
    let source := markedTowerOriginalFullSignatureALLProfilesSourceLabels
      (optionListing vertices) (some entry) (markedTowerReturnedPointedCellMarks entry marks) none depth hist
    (∀ original,mixed.backward (mixed.forward original)=original) ∧
    (∀ numeric,mixed.forward (mixed.backward numeric)=numeric) ∧
    (∀ graph,source.backward (source.forward graph)=graph) ∧
    (∀ code,source.forward (source.backward code)=code) ∧
    finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩=
      markedTowerNumericEntryDesignatedWCensus vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist := by
  let mixed := markedTowerOriginalMixedEntrySignatureLabels vertices entry marks depth hist
  have protectedSource := marked_tower_original_ENTIRE_marked_J_grouped_W_SOURCE_both_inverses_and_census
    (optionListing vertices) (some entry) none (markedTowerReturnedPointedCellMarks entry marks)
    (by simp) (by exact not_false) depth hist
  have count := (marked_tower_original_ENTIRE_mixed_entry_signature_stock_count vertices entry marks depth hist).trans
    (marked_tower_numeric_returned_ENTIRE_mixed_entry_designated_W_census
      vertices.elements.length (selectionSize vertices.elements marks) (decide (marks entry)) depth hist)
  exact ⟨mixed.left_inverse,mixed.right_inverse,protectedSource.1,protectedSource.2.1,count⟩

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

public theorem fr491_row_sum_split (rows : List MarkedTowerNumericChildRow)
    (bounded : ∀ row ∈ rows,row.2.1≤row.1) :
    (rows.map (fun row => row.1-row.2.1)).sum+(rows.map (fun row => row.2.1)).sum=
      (rows.map (fun row => row.1)).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have head := bounded row List.mem_cons_self
    have tail := ih (fun other member => bounded other (List.mem_cons_of_mem row member))
    simp only [List.map_cons,List.sum_cons]
    omega

public theorem fr491_member_size_le_sum (rows : List MarkedTowerNumericChildRow)
    (row : MarkedTowerNumericChildRow) (member : row∈rows) : row.1≤(rows.map (fun a => a.1)).sum := by
  induction rows with
  | nil => cases member
  | cons first rows ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp member with same | member
    · subst row; omega
    · have tail := ih member; omega

/-- The designated parent entry is a physical vertex distinct from all children. -/
theorem marked_tower_numeric_W_ENTIRE_child_size_partition
    (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked)) :
    loop.sing+loop.sigma+1+(loop.children.map (fun row => row.1)).sum=size := by
  have sizes := fr491_row_sum_split loop.children (fun row member => by have guard := loop.guards row member; omega)
  have plain := loop.plainTotal
  have marked := loop.markTotal
  cases entryMarked <;> simp only [Bool.not_true,Bool.not_false,bitValue] at validState plain marked <;> omega

/-- Every recursive child in the actual W graph/stock census is smaller. -/
theorem marked_tower_numeric_W_ENTIRE_strict_physical_child_size_descent
    (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked)) :
    ∀ row ∈ loop.children,row.1<size := by
  intro row member
  have total := marked_tower_numeric_W_ENTIRE_child_size_partition size marks entryMarked validState loop
  have bounded := fr491_member_size_le_sum loop.children row member
  omega

/-- The actual successive free/marked pool binomials, in child iteration order. -/
def markedTowerNumericChildRemainingPoolProduct {I : Type}
    (rows : List I) (free marks : Nat) (profile : I → MarkedTowerNumericChildRow) (weight : I → Int) : Int :=
  match rows with
  | [] => 1
  | i::rest =>
    ((Binomial free ((profile i).1-(profile i).2.1)*Binomial marks (profile i).2.1 : Nat) : Int)*weight i*
      markedTowerNumericChildRemainingPoolProduct rest
        (free-((profile i).1-(profile i).2.1)) (marks-(profile i).2.1) profile weight

public theorem fr491_prod_map_mul {I : Type} (rows : List I) (first second : I → Int) :
    (rows.map (fun i => first i*second i)).prod=(rows.map first).prod*(rows.map second).prod := by
  induction rows with
  | nil => rfl
  | cons i rows ih => simp only [List.map_cons,List.prod_cons,ih]; ac_rfl

theorem marked_tower_numeric_ENTIRE_child_remaining_pool_product
    {I : Type} (rows : List I) (free marks : Nat) (profile : I → MarkedTowerNumericChildRow) (weight : I → Int) :
    markedTowerNumericChildRemainingPoolProduct rows free marks profile weight=
      ((numericSequentialMultinomial free (rows.map (fun i => (profile i).1-(profile i).2.1))*
        numericSequentialMultinomial marks (rows.map (fun i => (profile i).2.1)) : Nat) : Int)*
        (rows.map weight).prod := by
  induction rows generalizing free marks with
  | nil => simp only [markedTowerNumericChildRemainingPoolProduct,List.map_nil,List.prod_nil,
      numericSequentialMultinomial,Nat.mul_one,Int.natCast_one,Int.mul_one]
  | cons i rows ih =>
    simp only [markedTowerNumericChildRemainingPoolProduct,List.map_cons,List.prod_cons,
      numericSequentialMultinomial,ih,Int.natCast_mul]
    ac_rfl

abbrev MarkedTowerNumericWTable := ∀ _size _marks : Nat,Bool → (depth : Nat) → (Fin depth → Nat) → Nat

noncomputable def markedTowerNumericWChildSignatureLift {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat)
    (inputs : Fin loop.children.length → Nat×Bool)
    (signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth) (i : Fin loop.children.length) : Int :=
  let signature := fun j => (signatures i j).val
  let inherited := markedTowerFullExitSignaturePrefix depth signature
  if (0<inherited ↔ (inputs i).2=true) then
    standaloneSelfcoreLift (inputs i).1 inherited (signature (Fin.last depth)) else 0

/-- Complete child signature convolution with the literal per-child remaining
    pools, entry designation, prefix gate and genuine scalar lift. -/
noncomputable def markedTowerNumericWRemainingPoolChildConvolution {plain marks : Nat}
    (table : MarkedTowerNumericWTable) (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) (hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) : Int :=
  ((markedTowerOrderedNumericChildFullSignaturesListing loop depth).elements.map (fun signatures =>
    (markedTowerOrderedNumericSignatureHardResidual loop depth hist hard signatures : Int)*
      markedTowerNumericChildRemainingPoolProduct (finListing loop.children.length).elements free proper
        (markedTowerNumericReturnedProfileRow loop) (fun i =>
          let row := markedTowerNumericReturnedProfileRow loop i
          (((if row.2.2 then row.2.1 else 1)*
            table row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val) : Nat) : Int)*
            markedTowerNumericWChildSignatureLift loop depth inputs signatures i))).sum

theorem marked_tower_numeric_W_ENTIRE_remaining_pool_FULL_signature_convolution
    {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) (hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) :
    markedTowerNumericWRemainingPoolChildConvolution markedTowerNumericEntryDesignatedWCensus
      loop free proper depth hist hard inputs=
      ((numericSequentialMultinomial free (loop.children.map (fun row => row.1-row.2.1))*
        numericSequentialMultinomial proper (loop.children.map (fun row => row.2.1)) : Nat) : Int)*
        markedTowerOrderedNumericMixedEntrySignatureHistogramConvolution loop depth hist hard inputs := by
  unfold markedTowerNumericWRemainingPoolChildConvolution markedTowerOrderedNumericMixedEntrySignatureHistogramConvolution
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro signatures _
  rw [marked_tower_numeric_ENTIRE_child_remaining_pool_product]
  have rows : ((finListing loop.children.length).elements.map (markedTowerNumericReturnedProfileRow loop))=loop.children := by
    apply List.ext_getElem
    · simp only [List.length_map,fin_listing_length]
    · intro k first second
      simp only [markedTowerNumericReturnedProfileRow,finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast]
  have frees : ((finListing loop.children.length).elements.map (fun i =>
      (markedTowerNumericReturnedProfileRow loop i).1-(markedTowerNumericReturnedProfileRow loop i).2.1))=
      loop.children.map (fun row => row.1-row.2.1) := by
    have mapped := congrArg (List.map (fun row : MarkedTowerNumericChildRow => row.1-row.2.1)) rows
    simpa only [List.map_map,Function.comp_def] using mapped
  have marked : ((finListing loop.children.length).elements.map (fun i =>
      (markedTowerNumericReturnedProfileRow loop i).2.1))=loop.children.map (fun row => row.2.1) := by
    have mapped := congrArg (List.map (fun row : MarkedTowerNumericChildRow => row.2.1)) rows
    simpa only [List.map_map,Function.comp_def] using mapped
  rw [frees,marked]
  simp only [←marked_tower_numeric_returned_ENTIRE_mixed_entry_designated_W_census,Int.natCast_mul]
  rw [fr491_prod_map_mul]
  unfold markedTowerOrderedNumericSignatureLiftProduct markedTowerNumericWChildSignatureLift
  ac_rfl


/-- The three literal _tt_children populations are actual graph partitions. -/
theorem marked_tower_numeric_W_ENTIRE_actual_remaining_child_pools
    (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked)) :
    (loop.children.map (fun row => row.1-row.2.1)).sum=
      size-marks-(loop.sing+bitValue (!entryMarked)) ∧
    (loop.children.map (fun row => row.2.1)).sum=marks-bitValue entryMarked-loop.sigma ∧
    (loop.children.map (fun row => row.1)).sum=size-1-loop.sigma-loop.sing := by
  have plain := loop.plainTotal
  have marked := loop.markTotal
  have sizeTotal := marked_tower_numeric_W_ENTIRE_child_size_partition size marks entryMarked validState loop
  cases entryMarked <;> simp only [Bool.not_true,Bool.not_false,bitValue] at validState plain marked ⊢ <;> omega

public theorem fr491_nat_scale_integer_toNat (n : Nat) (z : Int) :
    ((n : Int)*z).toNat=n*z.toNat := by
  cases z with
  | ofNat k =>
    change ((n : Int)*(k : Int)).toNat=n*k
    rw [←Int.natCast_mul,Int.toNat_natCast]
  | negSucc k =>
    change ((n : Int)*(-(k+1 : Nat) : Int)).toNat=n*0
    rw [Int.mul_neg,←Int.natCast_mul,Int.toNat_neg_natCast,Nat.mul_zero]

/-- All native FULL keys are retained; every child's weight is read from the
    supplied mathematical W table at depth+1. -/
noncomputable def markedTowerNumericWRemainingPoolFULLKeyCoefficient {plain marks : Nat}
    (table : MarkedTowerNumericWTable) (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((markedTowerOrderedNumericFullKeyListing loop).elements.map (fun key =>
    ((markedTowerOrderedNumericFullKeyNativeCoefficient loop key : Int)*
      markedTowerNumericWRemainingPoolChildConvolution table loop free proper depth hist
        (key.2.val-levelChildDegreeWordShots key.1)
        (markedTowerOrderedNumericFullKeySourceInputs loop key)).toNat)).sum

theorem marked_tower_numeric_W_ENTIRE_remaining_pool_ALL_FULL_key_coefficient
    {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (positive : ∀ row ∈ loop.children,0<row.2.1)
    (free proper depth : Nat) (hist : Fin depth → Nat) :
    markedTowerNumericWRemainingPoolFULLKeyCoefficient markedTowerNumericEntryDesignatedWCensus
      loop free proper depth hist=
      (numericSequentialMultinomial free (loop.children.map (fun row => row.1-row.2.1))*
        numericSequentialMultinomial proper (loop.children.map (fun row => row.2.1)))*
          markedTowerOrderedNumericFULLKeySignatureCoefficient loop depth hist := by
  unfold markedTowerNumericWRemainingPoolFULLKeyCoefficient markedTowerOrderedNumericFULLKeySignatureCoefficient
  simp only [ite_eq_left positive,marked_tower_numeric_W_ENTIRE_remaining_pool_FULL_signature_convolution]
  rw [←sum_map_mul_left_nat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  let scale := numericSequentialMultinomial free (loop.children.map (fun row => row.1-row.2.1))*
    numericSequentialMultinomial proper (loop.children.map (fun row => row.2.1))
  let kernel := markedTowerOrderedNumericMixedEntrySignatureHistogramConvolution loop depth hist
    (key.2.val-levelChildDegreeWordShots key.1) (markedTowerOrderedNumericFullKeySourceInputs loop key)
  change ((markedTowerOrderedNumericFullKeyNativeCoefficient loop key : Int)*((scale : Int)*kernel)).toNat=
    scale*((markedTowerOrderedNumericFullKeyNativeCoefficient loop key : Int)*kernel).toNat
  calc
    _=((scale : Int)*((markedTowerOrderedNumericFullKeyNativeCoefficient loop key : Int)*kernel)).toNat := by
      apply congrArg Int.toNat; ac_rfl
    _=_ := fr491_nat_scale_integer_toNat _ _

noncomputable def markedTowerNumericWRemainingPoolFULLSignatureTerm
    (table : MarkedTowerNumericWTable) (size marks : Nat) (entryMarked : Bool)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked))
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if ∀ row ∈ loop.children,0<row.2.1 then
    markedTowerNumericWParentLabelFactor size marks entryMarked loop.sigma loop.sing*
      markedTowerNumericWRemainingPoolFULLKeyCoefficient table loop
        (size-marks-(loop.sing+bitValue (!entryMarked))) (marks-bitValue entryMarked-loop.sigma) depth hist
  else 0

theorem marked_tower_numeric_W_ENTIRE_remaining_pool_FULL_term
    (size marks : Nat) (entryMarked : Bool)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked))
    (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerNumericWDesignatedFULLSignatureTerm size marks entryMarked loop depth hist=
      markedTowerNumericWRemainingPoolFULLSignatureTerm markedTowerNumericEntryDesignatedWCensus
        size marks entryMarked loop depth hist := by
  unfold markedTowerNumericWDesignatedFULLSignatureTerm markedTowerNumericWRemainingPoolFULLSignatureTerm
  by_cases positive : ∀ row ∈ loop.children,0<row.2.1
  · rw [ite_eq_left positive,ite_eq_left positive,
      marked_tower_numeric_W_ENTIRE_remaining_pool_ALL_FULL_key_coefficient loop positive]
    ac_rfl
  · rw [ite_eq_right positive,ite_eq_right positive]

noncomputable def markedTowerNumericWRemainingPoolRawFULLSignatureTerm
    (table : MarkedTowerNumericWTable) (size marks : Nat) (entryMarked : Bool)
    (code : Nat×Nat×List MarkedTowerNumericChildRow) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if valid : MarkedTowerReturnedArithmeticLoopCandidateValid
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) code then
    markedTowerNumericWRemainingPoolFULLSignatureTerm table size marks entryMarked
      (markedTowerReturnedArithmeticLoopFromRaw ⟨code,valid⟩) depth hist else 0

noncomputable def markedTowerNumericWRemainingPoolOrderedRowNumerator
    (table : MarkedTowerNumericWTable) (size marks : Nat) (entryMarked : Bool)
    (sigma j sing depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked)) j).map (fun rows =>
    markedTowerNumericWRemainingPoolRawFULLSignatureTerm table size marks entryMarked (sing,sigma,rows) depth hist)).sum

/-- Complete W iteration with the genuine remaining-pool child convolution.
    It is a functional of the child table, not a definition by graph counting. -/
noncomputable def markedTowerNumericWRemainingPoolStep (table : MarkedTowerNumericWTable)
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size then
    ((List.range (marks-bitValue entryMarked+1)).map (fun sigma =>
      ((List.range (marks-bitValue entryMarked+1)).map (fun j =>
        ((List.range size).map (fun sing =>
          markedTowerNumericWRemainingPoolOrderedRowNumerator table size marks entryMarked sigma j sing depth hist / Factorial j)).sum)).sum)).sum
  else 0

/-- The ENTIRE all-order census satisfies the remaining-pool W equation,
    reading each genuine recursive child table at depth+1. -/
theorem marked_tower_numeric_W_ENTIRE_remaining_pool_recursive_equation
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerNumericEntryDesignatedWCensus size marks entryMarked depth hist=
      markedTowerNumericWRemainingPoolStep markedTowerNumericEntryDesignatedWCensus size marks entryMarked depth hist := by
  unfold markedTowerNumericEntryDesignatedWCensus markedTowerNumericWRemainingPoolStep
  by_cases validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size
  · rw [ite_eq_left validState,ite_eq_left validState]
    apply congrArg List.sum
    apply List.map_congr_left
    intro sigma _
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    apply congrArg List.sum
    apply List.map_congr_left
    intro sing _
    apply congrArg (fun n => n/Factorial j)
    unfold markedTowerNumericWDesignatedOrderedRowNumerator markedTowerNumericWRemainingPoolOrderedRowNumerator
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    unfold markedTowerNumericWDesignatedRawFULLSignatureTerm markedTowerNumericWRemainingPoolRawFULLSignatureTerm
    by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid
        (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) (sing,sigma,rows)
    · rw [dite_eq_left valid,dite_eq_left valid]
      exact marked_tower_numeric_W_ENTIRE_remaining_pool_FULL_term size marks entryMarked
        (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩) depth hist
    · rw [dite_eq_right valid,dite_eq_right valid]
  · rw [ite_eq_right validState,ite_eq_right validState]

/-- This recursive equation counts the genuine independent original graph
    stock, including every full ancestor/minimum-exit signature. -/
theorem marked_tower_numeric_returned_ENTIRE_mixed_entry_remaining_pool_W_census
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerNumericMixedEntryReturnedSignatureCount size marks entryMarked depth hist=
      markedTowerNumericWRemainingPoolStep markedTowerNumericEntryDesignatedWCensus
        size marks entryMarked (depth+1) hist :=
  (marked_tower_numeric_returned_ENTIRE_mixed_entry_designated_W_census size marks entryMarked depth hist).trans
    (marked_tower_numeric_W_ENTIRE_remaining_pool_recursive_equation size marks entryMarked (depth+1) hist)

/-- BOTH independent mixed-entry stock maps and BOTH complete pointed SOURCE
    maps join the actual graph census to the recursive remaining-pool W equation. -/
theorem marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_remaining_pool_W_census
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let mixed := markedTowerOriginalMixedEntrySignatureLabels vertices entry marks depth hist
    let source := markedTowerOriginalFullSignatureALLProfilesSourceLabels
      (optionListing vertices) (some entry) (markedTowerReturnedPointedCellMarks entry marks) none depth hist
    (∀ original,mixed.backward (mixed.forward original)=original) ∧
    (∀ numeric,mixed.forward (mixed.backward numeric)=numeric) ∧
    (∀ graph,source.backward (source.forward graph)=graph) ∧
    (∀ code,source.forward (source.backward code)=code) ∧
    finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩=
      markedTowerNumericWRemainingPoolStep markedTowerNumericEntryDesignatedWCensus vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist := by
  have previous := marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_W_census
    vertices entry marks depth hist
  exact ⟨previous.1,previous.2.1,previous.2.2.1,previous.2.2.2.1,previous.2.2.2.2.trans
    (marked_tower_numeric_W_ENTIRE_remaining_pool_recursive_equation vertices.elements.length
      (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist)⟩


public theorem fr491_loop_convolution_smaller_child_congr
    (first second : MarkedTowerNumericWTable) (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked))
    (agree : ∀ childSize,childSize<size → ∀ childMarks childEntry childDepth childHist,
      first childSize childMarks childEntry childDepth childHist=second childSize childMarks childEntry childDepth childHist)
    (free proper depth : Nat) (hist : Fin depth → Nat) (hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) :
    markedTowerNumericWRemainingPoolChildConvolution first loop free proper depth hist hard inputs=
      markedTowerNumericWRemainingPoolChildConvolution second loop free proper depth hist hard inputs := by
  unfold markedTowerNumericWRemainingPoolChildConvolution
  apply congrArg List.sum
  apply List.map_congr_left
  intro signatures _
  apply congrArg (fun weight : Fin loop.children.length → Int =>
    (markedTowerOrderedNumericSignatureHardResidual loop depth hist hard signatures : Int)*
      markedTowerNumericChildRemainingPoolProduct (finListing loop.children.length).elements free proper
        (markedTowerNumericReturnedProfileRow loop) weight)
  funext i
  dsimp only
  have small := marked_tower_numeric_W_ENTIRE_strict_physical_child_size_descent size marks entryMarked validState loop
    (markedTowerNumericReturnedProfileRow loop i) (List.getElem_mem i.isLt)
  rw [agree _ small]

public theorem fr491_loop_term_smaller_child_congr
    (first second : MarkedTowerNumericWTable) (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked))
    (agree : ∀ childSize,childSize<size → ∀ childMarks childEntry childDepth childHist,
      first childSize childMarks childEntry childDepth childHist=second childSize childMarks childEntry childDepth childHist)
    (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerNumericWRemainingPoolFULLSignatureTerm first size marks entryMarked loop depth hist=
      markedTowerNumericWRemainingPoolFULLSignatureTerm second size marks entryMarked loop depth hist := by
  unfold markedTowerNumericWRemainingPoolFULLSignatureTerm
  by_cases positive : ∀ row ∈ loop.children,0<row.2.1
  · rw [ite_eq_left positive,ite_eq_left positive]
    apply congrArg (fun coefficient => markedTowerNumericWParentLabelFactor size marks entryMarked loop.sigma loop.sing*coefficient)
    unfold markedTowerNumericWRemainingPoolFULLKeyCoefficient
    apply congrArg List.sum
    apply List.map_congr_left
    intro key _
    apply congrArg (fun child => ((markedTowerOrderedNumericFullKeyNativeCoefficient loop key : Int)*child).toNat)
    exact fr491_loop_convolution_smaller_child_congr first second size marks entryMarked validState loop agree _ _ _ _ _ _
  · rw [ite_eq_right positive,ite_eq_right positive]

/-- The complete W functional depends only on strictly smaller physical
    children, derived from its actual partition rather than a grammar premise. -/
theorem marked_tower_numeric_W_ENTIRE_step_smaller_physical_children_congr
    (first second : MarkedTowerNumericWTable) (size marks : Nat) (entryMarked : Bool)
    (agree : ∀ childSize,childSize<size → ∀ childMarks childEntry childDepth childHist,
      first childSize childMarks childEntry childDepth childHist=second childSize childMarks childEntry childDepth childHist)
    (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerNumericWRemainingPoolStep first size marks entryMarked depth hist=
      markedTowerNumericWRemainingPoolStep second size marks entryMarked depth hist := by
  unfold markedTowerNumericWRemainingPoolStep
  by_cases validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size
  · rw [ite_eq_left validState,ite_eq_left validState]
    apply congrArg List.sum
    apply List.map_congr_left
    intro sigma _
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    apply congrArg List.sum
    apply List.map_congr_left
    intro sing _
    apply congrArg (fun n => n/Factorial j)
    unfold markedTowerNumericWRemainingPoolOrderedRowNumerator
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    unfold markedTowerNumericWRemainingPoolRawFULLSignatureTerm
    by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid
        (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) (sing,sigma,rows)
    · rw [dite_eq_left valid,dite_eq_left valid]
      exact fr491_loop_term_smaller_child_congr first second size marks entryMarked validState
        (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩) agree depth hist
    · rw [dite_eq_right valid,dite_eq_right valid]
  · rw [ite_eq_right validState,ite_eq_right validState]

/-- Iteration of the mathematical W functional. Physical-size descent below
    proves enough fuel for EVERY graph size, not finite-prefix agreement. -/
noncomputable def markedTowerNumericWFuelEvaluator : Nat → MarkedTowerNumericWTable
  | 0 => fun _ _ _ _ _ => 0
  | fuel+1 => markedTowerNumericWRemainingPoolStep (markedTowerNumericWFuelEvaluator fuel)

/-- Exact evaluation for every physical size at any adequate recursion fuel. -/
theorem marked_tower_numeric_W_ENTIRE_fuel_evaluator_exact
    (fuel size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat) (enough : size≤fuel) :
    markedTowerNumericWFuelEvaluator fuel size marks entryMarked depth hist=
      markedTowerNumericEntryDesignatedWCensus size marks entryMarked depth hist := by
  induction fuel generalizing size marks entryMarked depth with
  | zero =>
    have empty : size=0 := by omega
    subst size
    have invalid : ¬(bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤0) := by
      cases entryMarked <;> simp only [Bool.not_true,Bool.not_false,bitValue] <;> omega
    simp only [markedTowerNumericWFuelEvaluator,markedTowerNumericEntryDesignatedWCensus,ite_eq_right invalid]
  | succ fuel ih =>
    change markedTowerNumericWRemainingPoolStep (markedTowerNumericWFuelEvaluator fuel) size marks entryMarked depth hist=_
    calc
      _=markedTowerNumericWRemainingPoolStep markedTowerNumericEntryDesignatedWCensus size marks entryMarked depth hist := by
        apply marked_tower_numeric_W_ENTIRE_step_smaller_physical_children_congr
        intro childSize small childMarks childEntry childDepth childHist
        exact ih childSize childMarks childEntry childDepth childHist (by omega)
      _=_ := (marked_tower_numeric_W_ENTIRE_remaining_pool_recursive_equation size marks entryMarked depth hist).symm

noncomputable def markedTowerNumericWSizeEvaluator : MarkedTowerNumericWTable :=
  fun size marks entryMarked depth hist => markedTowerNumericWFuelEvaluator size size marks entryMarked depth hist

theorem marked_tower_numeric_W_ENTIRE_physical_size_evaluator_exact
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerNumericWSizeEvaluator size marks entryMarked depth hist=
      markedTowerNumericEntryDesignatedWCensus size marks entryMarked depth hist :=
  marked_tower_numeric_W_ENTIRE_fuel_evaluator_exact size size marks entryMarked depth hist (Nat.le_refl size)

/-- The terminating physical-size evaluator counts the ENTIRE original mixed
    returned stock for every size/mark state and every full exit signature. -/
theorem marked_tower_numeric_returned_ENTIRE_mixed_entry_physical_size_evaluator
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerNumericMixedEntryReturnedSignatureCount size marks entryMarked depth hist=
      markedTowerNumericWSizeEvaluator size marks entryMarked (depth+1) hist :=
  (marked_tower_numeric_returned_ENTIRE_mixed_entry_designated_W_census size marks entryMarked depth hist).trans
    (marked_tower_numeric_W_ENTIRE_physical_size_evaluator_exact size marks entryMarked (depth+1) hist).symm

/-- BOTH complete independent original stock/SOURCE map pairs join the whole
    all-order graph census to the terminating physical-size W evaluation. -/
theorem marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_W_size_evaluation
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let mixed := markedTowerOriginalMixedEntrySignatureLabels vertices entry marks depth hist
    let source := markedTowerOriginalFullSignatureALLProfilesSourceLabels
      (optionListing vertices) (some entry) (markedTowerReturnedPointedCellMarks entry marks) none depth hist
    (∀ original,mixed.backward (mixed.forward original)=original) ∧
    (∀ numeric,mixed.forward (mixed.backward numeric)=numeric) ∧
    (∀ graph,source.backward (source.forward graph)=graph) ∧
    (∀ code,source.forward (source.backward code)=code) ∧
    finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩=
      markedTowerNumericWSizeEvaluator vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist := by
  have previous := marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_W_census
    vertices entry marks depth hist
  exact ⟨previous.1,previous.2.1,previous.2.2.1,previous.2.2.2.1,previous.2.2.2.2.trans
    (marked_tower_numeric_W_ENTIRE_physical_size_evaluator_exact vertices.elements.length
      (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist).symm⟩

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- Literal ordered child size/mark/entry iteration with the production
    remaining populations; invalid entry states are retained at weight zero. -/
def markedTowerNumericWChildRowIteration : Nat → Nat → Nat → List (List MarkedTowerNumericChildRow)
  | 0,size,marks => if size=0 ∧ marks=0 then [[]] else []
  | j+1,size,marks =>
    (List.range' 2 (size-1)).flatMap (fun childSize =>
      (List.range' 1 (min marks childSize)).flatMap (fun childMarks =>
        boolListing.elements.flatMap (fun childEntry =>
          (markedTowerNumericWChildRowIteration j (size-childSize) (marks-childMarks)).map
            (fun rows => (childSize,childMarks,childEntry)::rows))))

public theorem fr492_size_range (size child : Nat) :
    child∈List.range' 2 (size-1) ↔ 2≤child ∧ child≤size := by
  rw [List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i,bound,rfl⟩; omega
  · rintro ⟨low,high⟩; exact ⟨child-2,by omega,by omega⟩

public theorem fr492_mark_range (marks size child : Nat) :
    child∈List.range' 1 (min marks size) ↔ 0<child ∧ child≤marks ∧ child≤size := by
  rw [List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i,bound,rfl⟩
    have left := Nat.min_le_left marks size
    have right := Nat.min_le_right marks size
    omega
  · rintro ⟨positive,left,right⟩
    have both := Nat.le_min.mpr ⟨left,right⟩
    exact ⟨child-1,by omega,by omega⟩

/-- Exact support of the remaining-size iteration, including both entry bits.
    No graph grammar is supplied as a hypothesis. -/
theorem marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership
    (j size marks : Nat) (rows : List MarkedTowerNumericChildRow) :
    rows∈markedTowerNumericWChildRowIteration j size marks ↔
      rows.length=j ∧ (rows.map (fun row => row.1)).sum=size ∧
      (rows.map (fun row => row.2.1)).sum=marks ∧
      ∀ row ∈ rows,2≤row.1 ∧ 0<row.2.1 ∧ row.2.1≤row.1 := by
  induction j generalizing size marks rows with
  | zero =>
    unfold markedTowerNumericWChildRowIteration
    by_cases empty : size=0 ∧ marks=0
    · rw [ite_eq_left empty]
      rcases empty with ⟨rfl,rfl⟩
      constructor
      · intro member; have same := List.mem_singleton.mp member; subst rows
        simp
      · intro valid
        exact List.mem_singleton.mpr (List.length_eq_zero_iff.mp valid.1)
    · rw [ite_eq_right empty]
      constructor
      · intro member; cases member
      · intro valid
        have same := List.length_eq_zero_iff.mp valid.1
        subst rows
        simp only [List.map_nil,List.sum_nil] at valid
        exact False.elim (empty ⟨valid.2.1.symm,valid.2.2.1.symm⟩)
  | succ j ih =>
    unfold markedTowerNumericWChildRowIteration
    constructor
    · intro member
      obtain ⟨childSize,sizeMember,member⟩ := List.mem_flatMap.mp member
      obtain ⟨childMarks,markMember,member⟩ := List.mem_flatMap.mp member
      obtain ⟨childEntry,_,member⟩ := List.mem_flatMap.mp member
      obtain ⟨tail,tailMember,rfl⟩ := List.mem_map.mp member
      have sizeGuard := (fr492_size_range size childSize).mp sizeMember
      have markGuard := (fr492_mark_range marks childSize childMarks).mp markMember
      have valid := (ih _ _ tail).mp tailMember
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      refine ⟨by omega,by omega,by omega,?_⟩
      intro row included
      rcases List.mem_cons.mp included with same | included
      · subst row; exact ⟨sizeGuard.1,markGuard.1,markGuard.2.2⟩
      · exact valid.2.2.2 row included
    · intro valid
      cases rows with
      | nil => simp only [List.length_nil] at valid; omega
      | cons row tail =>
        have first := valid.2.2.2 row List.mem_cons_self
        simp only [List.length_cons,List.map_cons,List.sum_cons] at valid
        have sizeMember := (fr492_size_range size row.1).mpr ⟨first.1,by omega⟩
        have markMember := (fr492_mark_range marks row.1 row.2.1).mpr ⟨first.2.1,by omega,first.2.2⟩
        apply List.mem_flatMap.mpr
        refine ⟨row.1,sizeMember,List.mem_flatMap.mpr ⟨row.2.1,markMember,?_⟩⟩
        apply List.mem_flatMap.mpr
        refine ⟨row.2.2,boolListing.complete _,List.mem_map.mpr ⟨tail,?_,by cases row; rfl⟩⟩
        apply (ih _ _ tail).mpr
        exact ⟨by omega,by omega,by omega,
          fun other included => valid.2.2.2 other (List.mem_cons_of_mem row included)⟩

/-- Every complete production row word is visited once. -/
theorem marked_tower_numeric_W_ENTIRE_dynamic_child_rows_nodup (j size marks : Nat) :
    (markedTowerNumericWChildRowIteration j size marks).Nodup := by
  induction j generalizing size marks with
  | zero =>
    unfold markedTowerNumericWChildRowIteration
    split <;> simp
  | succ j ih =>
    unfold markedTowerNumericWChildRowIteration
    apply flatMap_nodup_on (List.nodup_range')
    · intro childSize
      apply flatMap_nodup_on (List.nodup_range')
      · intro childMarks
        apply flatMap_nodup_on boolListing.nodup
        · intro childEntry
          exact nodup_map_on (ih _ _) (fun _ _ _ _ same => (List.cons.inj same).2)
        · intro first _ second _ different a memberA b memberB same
          obtain ⟨tailA,_,rfl⟩ := List.mem_map.mp memberA
          obtain ⟨tailB,_,rfl⟩ := List.mem_map.mp memberB
          exact different (congrArg (fun row : MarkedTowerNumericChildRow => row.2.2) (List.cons.inj same).1)
      · intro first _ second _ different a memberA b memberB same
        obtain ⟨entryA,_,memberA⟩ := List.mem_flatMap.mp memberA
        obtain ⟨entryB,_,memberB⟩ := List.mem_flatMap.mp memberB
        obtain ⟨tailA,_,rfl⟩ := List.mem_map.mp memberA
        obtain ⟨tailB,_,rfl⟩ := List.mem_map.mp memberB
        exact different (congrArg (fun row : MarkedTowerNumericChildRow => row.2.1) (List.cons.inj same).1)
    · intro first _ second _ different a memberA b memberB same
      obtain ⟨markA,_,memberA⟩ := List.mem_flatMap.mp memberA
      obtain ⟨markB,_,memberB⟩ := List.mem_flatMap.mp memberB
      obtain ⟨entryA,_,memberA⟩ := List.mem_flatMap.mp memberA
      obtain ⟨entryB,_,memberB⟩ := List.mem_flatMap.mp memberB
      obtain ⟨tailA,_,rfl⟩ := List.mem_map.mp memberA
      obtain ⟨tailB,_,rfl⟩ := List.mem_map.mp memberB
      exact different (congrArg (fun row : MarkedTowerNumericChildRow => row.1) (List.cons.inj same).1)

public theorem fr492_arithmetic_alphabet_nodup (plain marks : Nat) :
    (markedTowerReturnedArithmeticChildCandidates plain marks).Nodup := by
  apply flatMap_nodup_on (List.nodup_range)
  · intro size
    apply flatMap_nodup_on (List.nodup_range)
    · intro marked
      exact nodup_map_on boolListing.nodup
        (fun a _ b _ same => congrArg (fun row : MarkedTowerNumericChildRow => row.2.2) same)
    · intro a _ b _ different x hx y hy same
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
      exact different (congrArg (fun row : MarkedTowerNumericChildRow => row.2.1) same)
  · intro a _ b _ different x hx y hy same
    obtain ⟨xmark,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨ymark,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
    exact different (congrArg (fun row : MarkedTowerNumericChildRow => row.1) same)

public theorem fr492_word_supported {A : Type} (alphabet : List A) (word : List A)
    (supported : ∀ a ∈ word,a∈alphabet) : word∈fixedWordCandidates alphabet word.length := by
  induction word with
  | nil => exact List.mem_singleton.mpr rfl
  | cons a word ih =>
    exact List.mem_flatMap.mpr ⟨a,supported a List.mem_cons_self,
      List.mem_map.mpr ⟨word,ih (fun b member => supported b (List.mem_cons_of_mem a member)),rfl⟩⟩

/-- Actual stock acceptance, including the derived positive marked-fat rule.
    The literal child iterator itself also enumerates rejected entry states. -/
def MarkedTowerNumericWAcceptedOrderedRows (size marks : Nat) (entryMarked : Bool)
    (sigma sing : Nat) (rows : List MarkedTowerNumericChildRow) : Prop :=
  MarkedTowerReturnedArithmeticLoopCandidateValid
    (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) (sing,sigma,rows) ∧
  ∀ row ∈ rows,0<row.2.1

/-- The accepted stock is identical under complete bounded words and literal
    dynamic remaining-population iteration, each word appearing exactly once. -/
theorem marked_tower_numeric_W_ENTIRE_dynamic_child_rows_stock_permutation
    (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (sigma j sing : Nat) :
    ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked)) j).filter
        (fun rows => decide (MarkedTowerNumericWAcceptedOrderedRows size marks entryMarked sigma sing rows))).Perm
    ((markedTowerNumericWChildRowIteration j (size-1-sigma-sing) (marks-bitValue entryMarked-sigma)).filter
        (fun rows => decide (MarkedTowerNumericWAcceptedOrderedRows size marks entryMarked sigma sing rows))) := by
  apply (List.perm_ext_iff_of_nodup
    ((fixed_word_candidates_nodup (fr492_arithmetic_alphabet_nodup _ _) j).sublist List.filter_sublist)
    ((marked_tower_numeric_W_ENTIRE_dynamic_child_rows_nodup j _ _).sublist List.filter_sublist)).mpr
  intro rows
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨global,accepted⟩
    let loop := markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),accepted.1⟩
    have pools := marked_tower_numeric_W_ENTIRE_actual_remaining_child_pools size marks entryMarked validState loop
    apply And.intro _ accepted
    apply (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j _ _ rows).mpr
    refine ⟨fixed_word_candidates_length global,pools.2.2,pools.2.1,?_⟩
    intro row member
    have guard := accepted.1.2.2 row member
    exact ⟨guard.1,accepted.2 row member,by have free := guard.2.2; omega⟩
  · rintro ⟨dynamic,accepted⟩
    have iteration := (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j _ _ rows).mp dynamic
    let loop := markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),accepted.1⟩
    have bounds := marked_tower_returned_ENTIRE_arithmetic_loop_bounds loop
    apply And.intro _ accepted
    have supported := fr492_word_supported
      (markedTowerReturnedArithmeticChildCandidates
        (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked)) rows (by
      intro row member
      have bounded := bounds.2.2.2 row member
      apply List.mem_flatMap.mpr
      refine ⟨row.1,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨row.2.1,List.mem_range.mpr (by omega),?_⟩
      exact List.mem_map.mpr ⟨row.2.2,boolListing.complete _,rfl⟩)
    rw [iteration.1] at supported
    exact supported

/-- Rejected size/mark/entry rows have zero weight for ANY supplied W table. -/
theorem marked_tower_numeric_W_ENTIRE_rejected_ordered_row_zero
    (table : MarkedTowerNumericWTable) (size marks : Nat) (entryMarked : Bool)
    (sigma sing depth : Nat) (hist : Fin depth → Nat) (rows : List MarkedTowerNumericChildRow)
    (rejected : ¬MarkedTowerNumericWAcceptedOrderedRows size marks entryMarked sigma sing rows) :
    markedTowerNumericWRemainingPoolRawFULLSignatureTerm table size marks entryMarked (sing,sigma,rows) depth hist=0 := by
  unfold markedTowerNumericWRemainingPoolRawFULLSignatureTerm
  by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) (sing,sigma,rows)
  · rw [dite_eq_left valid]
    have notPositive : ¬(∀ row ∈ rows,0<row.2.1) := fun positive => rejected ⟨valid,positive⟩
    unfold markedTowerNumericWRemainingPoolFULLSignatureTerm
    change ¬(∀ row ∈ (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩).children,0<row.2.1) at notPositive
    rw [ite_eq_right notPositive]
  · rw [dite_eq_right valid]

public theorem fr492_sum_filter_zero {A : Type} (rows : List A) (guard : A → Prop)
    [DecidablePred guard] (weight : A → Nat) (zero : ∀ a ∈ rows,¬guard a → weight a=0) :
    ((rows.filter (fun a => decide (guard a))).map weight).sum=(rows.map weight).sum := by
  induction rows with
  | nil => rfl
  | cons a tail ih =>
    have remaining := ih (fun b included => zero b (List.mem_cons_of_mem a included))
    by_cases hit : guard a
    · simp [hit,remaining]
    · have first := zero a List.mem_cons_self hit
      simp [hit,first,remaining]

/-- Complete FULL-signature numerator with literal child row bounds and actual
    remaining sizes/marks. Zero weights retain the unpruned production iteration. -/
noncomputable def markedTowerNumericWDynamicOrderedRowNumerator
    (table : MarkedTowerNumericWTable) (size marks : Nat) (entryMarked : Bool)
    (sigma j sing depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((markedTowerNumericWChildRowIteration j (size-1-sigma-sing) (marks-bitValue entryMarked-sigma)).map
    (fun rows => markedTowerNumericWRemainingPoolRawFULLSignatureTerm table size marks entryMarked
      (sing,sigma,rows) depth hist)).sum

theorem marked_tower_numeric_W_ENTIRE_dynamic_ordered_row_FULL_numerator
    (table : MarkedTowerNumericWTable) (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (sigma j sing depth : Nat) (hist : Fin depth → Nat) :
    markedTowerNumericWRemainingPoolOrderedRowNumerator table size marks entryMarked sigma j sing depth hist=
      markedTowerNumericWDynamicOrderedRowNumerator table size marks entryMarked sigma j sing depth hist := by
  let accepted := MarkedTowerNumericWAcceptedOrderedRows size marks entryMarked sigma sing
  let weight := fun rows => markedTowerNumericWRemainingPoolRawFULLSignatureTerm table size marks entryMarked
    (sing,sigma,rows) depth hist
  let global := fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates
    (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked)) j
  let dynamic := markedTowerNumericWChildRowIteration j (size-1-sigma-sing) (marks-bitValue entryMarked-sigma)
  have zero : ∀ rows,¬accepted rows → weight rows=0 := fun rows rejected =>
    marked_tower_numeric_W_ENTIRE_rejected_ordered_row_zero table size marks entryMarked sigma sing depth hist rows rejected
  have first := fr492_sum_filter_zero global accepted weight (fun rows _ => zero rows)
  have second := fr492_sum_filter_zero dynamic accepted weight (fun rows _ => zero rows)
  have perm := marked_tower_numeric_W_ENTIRE_dynamic_child_rows_stock_permutation size marks entryMarked validState sigma j sing
  exact first.symm.trans ((permutation_sum_nat (perm.map weight)).trans second)

/-- Mathematical W step with literal dynamic _tt_children row enumeration.
    FULL-key/signature weights and final exact J! division are retained. -/
noncomputable def markedTowerNumericWDynamicChildStep (table : MarkedTowerNumericWTable)
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size then
    ((List.range (marks-bitValue entryMarked+1)).map (fun sigma =>
      ((List.range (marks-bitValue entryMarked+1)).map (fun j =>
        ((List.range size).map (fun sing =>
          markedTowerNumericWDynamicOrderedRowNumerator table size marks entryMarked sigma j sing depth hist / Factorial j)).sum)).sum)).sum
  else 0

/-- Exact dynamic row enumeration is a bridge for arbitrary W child tables. -/
theorem marked_tower_numeric_W_ENTIRE_dynamic_child_step
    (table : MarkedTowerNumericWTable) (size marks : Nat) (entryMarked : Bool)
    (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerNumericWRemainingPoolStep table size marks entryMarked depth hist=
      markedTowerNumericWDynamicChildStep table size marks entryMarked depth hist := by
  unfold markedTowerNumericWRemainingPoolStep markedTowerNumericWDynamicChildStep
  by_cases validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size
  · rw [ite_eq_left validState,ite_eq_left validState]
    apply congrArg List.sum
    apply List.map_congr_left
    intro sigma _
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    apply congrArg List.sum
    apply List.map_congr_left
    intro sing _
    apply congrArg (fun n => n/Factorial j)
    exact marked_tower_numeric_W_ENTIRE_dynamic_ordered_row_FULL_numerator table size marks entryMarked validState sigma j sing depth hist
  · rw [ite_eq_right validState,ite_eq_right validState]

/-- EVERY size and FULL signature of the exact terminating W evaluator obeys
    literal remaining-size child iteration, including both entry bits. -/
theorem marked_tower_numeric_W_ENTIRE_physical_size_evaluator_dynamic_equation
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerNumericWSizeEvaluator size marks entryMarked depth hist=
      markedTowerNumericWDynamicChildStep markedTowerNumericWSizeEvaluator size marks entryMarked depth hist := by
  have table : markedTowerNumericWSizeEvaluator=markedTowerNumericEntryDesignatedWCensus := by
    funext childSize childMarks childEntry childDepth childHist
    exact marked_tower_numeric_W_ENTIRE_physical_size_evaluator_exact childSize childMarks childEntry childDepth childHist
  rw [table]
  exact (marked_tower_numeric_W_ENTIRE_remaining_pool_recursive_equation size marks entryMarked depth hist).trans
    (marked_tower_numeric_W_ENTIRE_dynamic_child_step markedTowerNumericEntryDesignatedWCensus size marks entryMarked depth hist)

/-- Genuine all-order original returned graph count uses exact physical-size
    child evaluation and the literal dynamic row iteration at every FULL signature. -/
theorem marked_tower_numeric_returned_ENTIRE_mixed_entry_dynamic_child_evaluation
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerNumericMixedEntryReturnedSignatureCount size marks entryMarked depth hist=
      markedTowerNumericWDynamicChildStep markedTowerNumericWSizeEvaluator size marks entryMarked (depth+1) hist :=
  (marked_tower_numeric_returned_ENTIRE_mixed_entry_physical_size_evaluator size marks entryMarked depth hist).trans
    (marked_tower_numeric_W_ENTIRE_physical_size_evaluator_dynamic_equation size marks entryMarked (depth+1) hist)

/-- BOTH complete independent original stock maps and BOTH protected pointed
    SOURCE maps join the ENTIRE graph census to literal dynamic child iteration. -/
theorem marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_dynamic_child_evaluation
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let mixed := markedTowerOriginalMixedEntrySignatureLabels vertices entry marks depth hist
    let source := markedTowerOriginalFullSignatureALLProfilesSourceLabels
      (optionListing vertices) (some entry) (markedTowerReturnedPointedCellMarks entry marks) none depth hist
    (∀ original,mixed.backward (mixed.forward original)=original) ∧
    (∀ numeric,mixed.forward (mixed.backward numeric)=numeric) ∧
    (∀ graph,source.backward (source.forward graph)=graph) ∧
    (∀ code,source.forward (source.backward code)=code) ∧
    finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩=
      markedTowerNumericWDynamicChildStep markedTowerNumericWSizeEvaluator vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist := by
  have previous := marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_W_size_evaluation
    vertices entry marks depth hist
  exact ⟨previous.1,previous.2.1,previous.2.2.1,previous.2.2.2.1,previous.2.2.2.2.trans
    (marked_tower_numeric_W_ENTIRE_physical_size_evaluator_dynamic_equation vertices.elements.length
      (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist)⟩

public theorem fr492_minimum_row_populations (rows : List MarkedTowerNumericChildRow)
    (guards : ∀ row ∈ rows,2≤row.1 ∧ 0<row.2.1 ∧ row.2.1≤row.1) :
    2*rows.length≤(rows.map (fun row => row.1)).sum ∧
    rows.length≤(rows.map (fun row => row.2.1)).sum := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have first := guards row List.mem_cons_self
    have tail := ih (fun other member => guards other (List.mem_cons_of_mem row member))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- The production early guards follow from the actual remaining-population
    iterator: each fat child consumes at least two vertices and one mark. -/
theorem marked_tower_numeric_W_ENTIRE_dynamic_child_rows_minimum_populations
    (j size marks : Nat) (rows : List MarkedTowerNumericChildRow)
    (member : rows∈markedTowerNumericWChildRowIteration j size marks) :
    2*j≤size ∧ j≤marks ∧ (j=0 → size=0 ∧ marks=0) := by
  have exactRows := (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j size marks rows).mp member
  have lower := fr492_minimum_row_populations rows exactRows.2.2.2
  refine ⟨by omega,by omega,?_⟩
  intro empty
  have same : rows=[] := List.length_eq_zero_iff.mp (exactRows.1.trans empty)
  subst rows
  simpa only [List.map_nil,List.sum_nil] using And.intro exactRows.2.1.symm exactRows.2.2.1.symm

/-- Native _tt_children early rejection leaves an empty ordered row stock. -/
theorem marked_tower_numeric_W_ENTIRE_dynamic_child_rows_early_rejection
    (j size marks : Nat)
    (rejected : (j=0 ∧ (size≠0 ∨ marks≠0)) ∨ marks<j ∨ size<2*j) :
    markedTowerNumericWChildRowIteration j size marks=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro rows member
  have lower := marked_tower_numeric_W_ENTIRE_dynamic_child_rows_minimum_populations j size marks rows member
  rcases rejected with ⟨empty,different⟩ | smallMarks | smallSize
  · have exactEmpty := lower.2.2 empty
    rcases different with different | different
    · exact different exactEmpty.1
    · exact different exactEmpty.2
  · omega
  · omega

/-- All actual production early guards may be applied before FULL key/signature
    accumulation without changing any coefficient. -/
theorem marked_tower_numeric_W_ENTIRE_dynamic_FULL_numerator_early_rejection
    (table : MarkedTowerNumericWTable) (size marks : Nat) (entryMarked : Bool)
    (sigma j sing depth : Nat) (hist : Fin depth → Nat)
    (rejected : (j=0 ∧ (size-1-sigma-sing≠0 ∨ marks-bitValue entryMarked-sigma≠0)) ∨
      marks-bitValue entryMarked-sigma<j ∨ size-1-sigma-sing<2*j) :
    markedTowerNumericWDynamicOrderedRowNumerator table size marks entryMarked sigma j sing depth hist=0 := by
  unfold markedTowerNumericWDynamicOrderedRowNumerator
  rw [marked_tower_numeric_W_ENTIRE_dynamic_child_rows_early_rejection j _ _ rejected]
  rfl

/-- Invalid recursive entry/mark states have zero weight at EVERY signature;
    they are derived rejections within the literal two-entry-bit iteration. -/
theorem marked_tower_numeric_W_ENTIRE_physical_size_invalid_state_zero
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat)
    (invalid : ¬(bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)) :
    markedTowerNumericWSizeEvaluator size marks entryMarked depth hist=0 := by
  rw [marked_tower_numeric_W_ENTIRE_physical_size_evaluator_exact]
  unfold markedTowerNumericEntryDesignatedWCensus
  rw [ite_eq_right invalid]

/-- The complete native dynamic numerator has exact J! divisibility. It retains
    ALL ordered rows and FULL keys before division, as required by divmod. -/
theorem marked_tower_numeric_W_ENTIRE_dynamic_group_exact_factorial_divisibility
    (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (sigma j sing depth : Nat) (hist : Fin (depth+1) → Nat)
    (sigmaBound : sigma<marks-bitValue entryMarked+1)
    (arityBound : j<marks-bitValue entryMarked+1) :
    ∃ q,markedTowerNumericWDynamicOrderedRowNumerator markedTowerNumericWSizeEvaluator
      size marks entryMarked sigma j sing (depth+1) hist=q*Factorial j := by
  have table : markedTowerNumericWSizeEvaluator=markedTowerNumericEntryDesignatedWCensus := by
    funext childSize childMarks childEntry childDepth childHist
    exact marked_tower_numeric_W_ENTIRE_physical_size_evaluator_exact childSize childMarks childEntry childDepth childHist
  rw [table,←marked_tower_numeric_W_ENTIRE_dynamic_ordered_row_FULL_numerator
    markedTowerNumericEntryDesignatedWCensus size marks entryMarked validState]
  have original : markedTowerNumericWDesignatedOrderedRowNumerator size marks entryMarked sigma j sing (depth+1) hist=
      markedTowerNumericWRemainingPoolOrderedRowNumerator markedTowerNumericEntryDesignatedWCensus
        size marks entryMarked sigma j sing (depth+1) hist := by
    unfold markedTowerNumericWDesignatedOrderedRowNumerator markedTowerNumericWRemainingPoolOrderedRowNumerator
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    unfold markedTowerNumericWDesignatedRawFULLSignatureTerm markedTowerNumericWRemainingPoolRawFULLSignatureTerm
    by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid
        (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) (sing,sigma,rows)
    · rw [dite_eq_left valid,dite_eq_left valid]
      exact marked_tower_numeric_W_ENTIRE_remaining_pool_FULL_term size marks entryMarked
        (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩) (depth+1) hist
    · rw [dite_eq_right valid,dite_eq_right valid]
  rw [←original]
  exact marked_tower_numeric_W_ENTIRE_designated_group_exact_factorial_divisibility
    size marks entryMarked validState sigma j sing depth hist sigmaBound arityBound

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

/-- Every coordinate counts actual vertices in an original return-tag fiber. -/
theorem marked_tower_original_returned_ENTIRE_full_signature_physical_bound
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth) (i : Fin (depth+1)) :
    markedTowerOriginalReturnedFullSignature vertices header marks fresh depth data i≤vertices.elements.length := by
  unfold markedTowerOriginalReturnedFullSignature tagFiberListing
  calc
    _=selectionSize vertices.elements (fun a => data.snd.val a=some i) := selection_size_listing _ _
    _≤vertices.elements.length := selection_size_bound _ _

/-- Out-of-population signatures have no original graph/tag objects. -/
theorem marked_tower_original_returned_ENTIRE_outside_full_signature_zero
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat) (outside : ∃ i,vertices.elements.length<hist i) :
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=0 := by
  apply cardinality_empty _
  intro data
  obtain ⟨i,large⟩ := outside
  have bound := marked_tower_original_returned_ENTIRE_full_signature_physical_bound
    vertices header marks fresh depth data.val i
  have same := congrArg (fun h : Fin (depth+1) → Nat => h i) data.property
  rw [same] at bound
  omega

/-- The canonical option population includes the actual physical fresh return. -/
theorem marked_tower_numeric_W_ENTIRE_canonical_full_population_size
    (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size) :
    (optionListing (markedTowerNumericReturnedCellListing (marks-bitValue entryMarked)
      (size-marks-bitValue (!entryMarked)))).elements.length=size+1 := by
  rw [option_listing_size]
  simp only [markedTowerNumericReturnedCellListing,sumListing,List.length_append,List.length_map,fin_listing_length]
  cases entryMarked <;> simp only [Bool.not_true,Bool.not_false,bitValue] at validState ⊢ <;> omega

/-- Complete finite support of W follows from the original graph population,
    for EVERY depth/signature, including invalid entry states. -/
theorem marked_tower_numeric_W_ENTIRE_physical_size_full_signature_support
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat)
    (outside : ∃ i,size+1<hist i) :
    markedTowerNumericWSizeEvaluator size marks entryMarked depth hist=0 := by
  by_cases validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size
  · cases depth with
    | zero => obtain ⟨i,_⟩ := outside; exact Fin.elim0 i
    | succ depth =>
      rw [←marked_tower_numeric_returned_ENTIRE_mixed_entry_physical_size_evaluator]
      unfold markedTowerNumericMixedEntryReturnedSignatureCount
      rw [ite_eq_left validState]
      unfold markedTowerNumericFixedEntryReturnedSignatureCount markedTowerNumericOriginalReturnedFullSignatureCount
      rw [marked_tower_original_returned_ENTIRE_outside_full_signature_zero]
      · exact Nat.mul_zero _
      · rw [marked_tower_numeric_W_ENTIRE_canonical_full_population_size size marks entryMarked validState]
        exact outside
  · exact marked_tower_numeric_W_ENTIRE_physical_size_invalid_state_zero size marks entryMarked depth hist validState

noncomputable def markedTowerNumericWFullSignatureBox (size depth : Nat) :
    FiniteListing (Fin depth → Fin (size+2)) :=
  generalPiListing (finListing depth) (fun _ => finListing (size+2))

/-- Sparse output representation of the independently recursive physical-size
    evaluator. Literal prefix/hard-histogram construction is a separate bridge. -/
noncomputable def markedTowerNumericWSparseTable (size marks : Nat) (entryMarked : Bool) (depth : Nat) :
    List ((Fin depth → Nat)×Nat) :=
  (((markedTowerNumericWFullSignatureBox size depth).elements.map (fun boxed =>
    (fun i => (boxed i).val,markedTowerNumericWSizeEvaluator size marks entryMarked depth (fun i => (boxed i).val)))).filter
      (fun entry => decide (entry.2≠0)))

noncomputable def markedTowerNumericWSparseRead {depth : Nat}
    (table : List ((Fin depth → Nat)×Nat)) (hist : Fin depth → Nat) : Nat :=
  match table with
  | [] => 0
  | entry::rest => if entry.1=hist then entry.2 else markedTowerNumericWSparseRead rest hist

noncomputable def markedTowerNumericWSparseGetter : MarkedTowerNumericWTable :=
  fun size marks entryMarked depth hist =>
    markedTowerNumericWSparseRead (markedTowerNumericWSparseTable size marks entryMarked depth) hist

theorem marked_tower_numeric_W_ENTIRE_sparse_entry_membership
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat) (value : Nat) :
    (hist,value)∈markedTowerNumericWSparseTable size marks entryMarked depth ↔
      value=markedTowerNumericWSizeEvaluator size marks entryMarked depth hist ∧ value≠0 := by
  unfold markedTowerNumericWSparseTable
  rw [List.mem_filter]
  constructor
  · intro member
    obtain ⟨boxed,_,same⟩ := List.mem_map.mp member.1
    have key := congrArg Prod.fst same
    have val := congrArg Prod.snd same
    exact ⟨val.symm.trans (congrArg (markedTowerNumericWSizeEvaluator size marks entryMarked depth) key),
      of_decide_eq_true member.2⟩
  · intro accepted
    have bounded : ∀ i,hist i<size+2 := by
      intro i
      apply Classical.byContradiction
      intro large
      have zero := marked_tower_numeric_W_ENTIRE_physical_size_full_signature_support size marks entryMarked depth hist
        ⟨i,by omega⟩
      exact accepted.2 (accepted.1.trans zero)
    let boxed : Fin depth → Fin (size+2) := fun i => ⟨hist i,bounded i⟩
    refine ⟨List.mem_map.mpr ⟨boxed,(markedTowerNumericWFullSignatureBox size depth).complete boxed,?_⟩,?_⟩
    · exact Prod.ext rfl accepted.1.symm
    · exact decide_eq_true accepted.2

theorem marked_tower_numeric_W_ENTIRE_sparse_keys_unique
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) :
    ((markedTowerNumericWSparseTable size marks entryMarked depth).map Prod.fst).Nodup := by
  have original : (((markedTowerNumericWFullSignatureBox size depth).elements.map
      (fun boxed => (fun i => (boxed i).val,
        markedTowerNumericWSizeEvaluator size marks entryMarked depth (fun i => (boxed i).val)))).map Prod.fst).Nodup := by
    rw [List.map_map]
    apply nodup_map_on (markedTowerNumericWFullSignatureBox size depth).nodup
    intro first _ second _ same
    funext i
    exact Fin.ext (congrArg (fun h : Fin depth → Nat => h i) same)
  exact original.sublist (List.Sublist.map _ List.filter_sublist)

public theorem fr493_sparse_read_member {depth : Nat} (table : List ((Fin depth → Nat)×Nat))
    (unique : (table.map Prod.fst).Nodup) (entry : (Fin depth → Nat)×Nat) (member : entry∈table) :
    markedTowerNumericWSparseRead table entry.1=entry.2 := by
  induction table with
  | nil => cases member
  | cons first rest ih =>
    have clean := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with same | remains
    · subst first
      simp only [markedTowerNumericWSparseRead,ite_true]
    · have different : first.1≠entry.1 := by
        intro same
        exact clean.1 (List.mem_map.mpr ⟨entry,remains,same.symm⟩)
      rw [markedTowerNumericWSparseRead,ite_eq_right different]
      exact ih clean.2 remains

public theorem fr493_sparse_read_absent {depth : Nat} (table : List ((Fin depth → Nat)×Nat))
    (hist : Fin depth → Nat) (absent : ∀ entry∈table,entry.1≠hist) :
    markedTowerNumericWSparseRead table hist=0 := by
  induction table with
  | nil => rfl
  | cons first rest ih =>
    rw [markedTowerNumericWSparseRead,ite_eq_right (absent first (by simp))]
    exact ih (fun entry member => absent entry (by simp only [List.mem_cons]; exact Or.inr member))

/-- Literal first-key read, with absent keys zero, equals the independent W
    evaluator at EVERY unbounded signature, including invalid states. -/
theorem marked_tower_numeric_W_ENTIRE_sparse_getter_exact
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerNumericWSparseGetter size marks entryMarked depth hist=
      markedTowerNumericWSizeEvaluator size marks entryMarked depth hist := by
  unfold markedTowerNumericWSparseGetter
  by_cases zero : markedTowerNumericWSizeEvaluator size marks entryMarked depth hist=0
  · rw [zero]
    apply fr493_sparse_read_absent
    intro entry member same
    have valid := (marked_tower_numeric_W_ENTIRE_sparse_entry_membership size marks entryMarked depth entry.1 entry.2).mp member
    rw [same,zero] at valid
    exact valid.2 valid.1
  · apply fr493_sparse_read_member _ (marked_tower_numeric_W_ENTIRE_sparse_keys_unique size marks entryMarked depth)
      (hist,markedTowerNumericWSizeEvaluator size marks entryMarked depth hist)
    exact (marked_tower_numeric_W_ENTIRE_sparse_entry_membership size marks entryMarked depth hist _).mpr ⟨rfl,zero⟩

theorem marked_tower_numeric_W_ENTIRE_sparse_getter_table_exact :
    markedTowerNumericWSparseGetter=markedTowerNumericWSizeEvaluator := by
  funext size marks entryMarked depth hist
  exact marked_tower_numeric_W_ENTIRE_sparse_getter_exact size marks entryMarked depth hist


/-- The sparse representation is empty at every rejected native entry state. -/
theorem marked_tower_numeric_W_ENTIRE_sparse_invalid_state_empty
    (size marks : Nat) (entryMarked : Bool) (depth : Nat)
    (invalid : ¬(bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)) :
    markedTowerNumericWSparseTable size marks entryMarked depth=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro entry member
  have valid := (marked_tower_numeric_W_ENTIRE_sparse_entry_membership size marks entryMarked depth entry.1 entry.2).mp member
  have zero := marked_tower_numeric_W_ENTIRE_physical_size_invalid_state_zero size marks entryMarked depth entry.1 invalid
  exact valid.2 (valid.1.trans zero)

/-- Complete FULL-signature combinations whose EVERY child occurs in its exact
    sparse W table. The original independent child roster is retained. -/
noncomputable def markedTowerNumericWSparseChildSignatureStock {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat) :
    List (MarkedTowerOrderedNumericChildFullSignatures loop depth) :=
  (markedTowerOrderedNumericChildFullSignaturesListing loop depth).elements.filter (fun signatures =>
    decide (∀ i,let row := markedTowerNumericReturnedProfileRow loop i
      markedTowerNumericWSizeEvaluator row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val)≠0))

theorem marked_tower_numeric_W_ENTIRE_sparse_child_stock_membership
    {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat)
    (signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth) :
    signatures∈markedTowerNumericWSparseChildSignatureStock loop depth ↔
      ∀ i,let row := markedTowerNumericReturnedProfileRow loop i
        (fun j => (signatures i j).val,
          markedTowerNumericWSizeEvaluator row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val))∈
            markedTowerNumericWSparseTable row.1 row.2.1 row.2.2 (depth+1) := by
  unfold markedTowerNumericWSparseChildSignatureStock
  rw [List.mem_filter]
  simp only [(markedTowerOrderedNumericChildFullSignaturesListing loop depth).complete signatures,true_and,
    decide_eq_true_eq,marked_tower_numeric_W_ENTIRE_sparse_entry_membership,true_and]

noncomputable def markedTowerNumericWSparseChildConvolution {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) (hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) : Int :=
  ((markedTowerNumericWSparseChildSignatureStock loop depth).map (fun signatures =>
    (markedTowerOrderedNumericSignatureHardResidual loop depth hist hard signatures : Int)*
      markedTowerNumericChildRemainingPoolProduct (finListing loop.children.length).elements free proper
        (markedTowerNumericReturnedProfileRow loop) (fun i =>
          let row := markedTowerNumericReturnedProfileRow loop i
          (((if row.2.2 then row.2.1 else 1)*
            markedTowerNumericWSparseGetter row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val) : Nat) : Int)*
            markedTowerNumericWChildSignatureLift loop depth inputs signatures i))).sum

public theorem fr493_remaining_pool_product_zero {I : Type}
    (rows : List I) (free marks : Nat) (profile : I → MarkedTowerNumericChildRow) (weight : I → Int)
    (i : I) (member : i∈rows) (zero : weight i=0) :
    markedTowerNumericChildRemainingPoolProduct rows free marks profile weight=0 := by
  induction rows generalizing free marks with
  | nil => cases member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with same | remains
    · subst first
      rw [markedTowerNumericChildRemainingPoolProduct,zero,Int.mul_zero,Int.zero_mul]
    · rw [markedTowerNumericChildRemainingPoolProduct,ih _ _ remains,Int.mul_zero]

public theorem fr493_sum_filter_zero {I : Type} (rows : List I) (keep : I → Bool) (weight : I → Int)
    (zero : ∀ i∈rows,keep i=false → weight i=0) :
    (rows.map weight).sum=((rows.filter keep).map weight).sum := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    have tail := ih (fun k member => zero k (by simp only [List.mem_cons]; exact Or.inr member))
    cases chosen : keep i with
    | false => simp only [List.filter_cons,chosen,List.map_cons,List.sum_cons,
        zero i (by simp) chosen,Int.zero_add,tail,Bool.false_eq_true,ite_false]
    | true => simp only [List.filter_cons,chosen,List.map_cons,List.sum_cons,tail,ite_true]

/-- Omitting zero sparse child entries preserves the ENTIRE FULL-signature
    convolution, with all remaining-pool binomials, entry factors and lifts. -/
theorem marked_tower_numeric_W_ENTIRE_sparse_child_convolution_exact
    {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) (hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) :
    markedTowerNumericWRemainingPoolChildConvolution markedTowerNumericWSizeEvaluator
      loop free proper depth hist hard inputs=
      markedTowerNumericWSparseChildConvolution loop free proper depth hist hard inputs := by
  unfold markedTowerNumericWRemainingPoolChildConvolution markedTowerNumericWSparseChildConvolution
    markedTowerNumericWSparseChildSignatureStock
  rw [marked_tower_numeric_W_ENTIRE_sparse_getter_table_exact]
  apply fr493_sum_filter_zero
  intro signatures _ rejected
  have failure : ¬∀ i,let row := markedTowerNumericReturnedProfileRow loop i
      markedTowerNumericWSizeEvaluator row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val)≠0 := by
    intro all
    have chosen := decide_eq_true all
    rw [rejected] at chosen
    exact Bool.noConfusion chosen
  have absent : ∃ i,let row := markedTowerNumericReturnedProfileRow loop i
      markedTowerNumericWSizeEvaluator row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val)=0 := by
    apply Classical.byContradiction
    intro none
    exact failure (fun i zero => none ⟨i,zero⟩)
  obtain ⟨i,zero⟩ := absent
  have product := fr493_remaining_pool_product_zero (finListing loop.children.length).elements free proper
    (markedTowerNumericReturnedProfileRow loop) (fun k =>
      let row := markedTowerNumericReturnedProfileRow loop k
      (((if row.2.2 then row.2.1 else 1)*
        markedTowerNumericWSizeEvaluator row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures k j).val) : Nat) : Int)*
        markedTowerNumericWChildSignatureLift loop depth inputs signatures k) i ((finListing _).complete i)
    (by dsimp only; rw [zero,Nat.mul_zero,Int.natCast_zero,Int.zero_mul])
  rw [product,Int.mul_zero]

/-- Literal dynamic W iteration can read all children through exact sparse
    first-key getters, including absent/invalid entries. -/
theorem marked_tower_numeric_W_ENTIRE_sparse_dynamic_equation
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerNumericWSparseGetter size marks entryMarked depth hist=
      markedTowerNumericWDynamicChildStep markedTowerNumericWSparseGetter size marks entryMarked depth hist := by
  rw [marked_tower_numeric_W_ENTIRE_sparse_getter_table_exact]
  exact marked_tower_numeric_W_ENTIRE_physical_size_evaluator_dynamic_equation size marks entryMarked depth hist

/-- BOTH independent original mixed stock maps and BOTH original pointed
    SOURCE maps join the complete graph census to sparse reads AND the actual
    dynamic child iteration through those same sparse reads. -/
theorem marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_sparse_W_evaluation
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let mixed := markedTowerOriginalMixedEntrySignatureLabels vertices entry marks depth hist
    let source := markedTowerOriginalFullSignatureALLProfilesSourceLabels
      (optionListing vertices) (some entry) (markedTowerReturnedPointedCellMarks entry marks) none depth hist
    (∀ original,mixed.backward (mixed.forward original)=original) ∧
    (∀ numeric,mixed.forward (mixed.backward numeric)=numeric) ∧
    (∀ graph,source.backward (source.forward graph)=graph) ∧
    (∀ code,source.forward (source.backward code)=code) ∧
    finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩=
      markedTowerNumericWSparseGetter vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist ∧
    finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩=
      markedTowerNumericWDynamicChildStep markedTowerNumericWSparseGetter vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist := by
  rw [marked_tower_numeric_W_ENTIRE_sparse_getter_table_exact]
  have counts := marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_W_size_evaluation
    vertices entry marks depth hist
  exact ⟨counts.1,counts.2.1,counts.2.2.1,counts.2.2.2.1,counts.2.2.2.2,
    counts.2.2.2.2.trans (marked_tower_numeric_W_ENTIRE_physical_size_evaluator_dynamic_equation
      vertices.elements.length (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist)⟩

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- Literal get(default0), add and assignment updates, skipping zero increments. -/
noncomputable def markedTowerHistogramAddEntry {K : Type} (table : FiniteWeightedTable K) (entry : K×Int) :
    FiniteWeightedTable K :=
  if entry.2=0 then table else
    standaloneCfgDictionaryWrite (entry.1,standaloneCfgDictionaryRead table entry.1+entry.2) table

noncomputable def markedTowerHistogramAccumulate {K : Type} (entries : FiniteWeightedTable K) :
    FiniteWeightedTable K := entries.foldl markedTowerHistogramAddEntry []

public theorem fr494_hist_add_observation {K : Type} (table : FiniteWeightedTable K)
    (entry : K×Int) (observe : K → Int) :
    weightedTableObservation (markedTowerHistogramAddEntry table entry) observe=
      weightedTableObservation table observe+entry.2*observe entry.1 := by
  unfold markedTowerHistogramAddEntry
  by_cases zero : entry.2=0
  · rw [ite_eq_left zero,zero,Int.zero_mul,Int.add_zero]
  · rw [ite_eq_right zero,standalone_cfg_dictionary_assignment_as_increment,
      weighted_table_insert_observation]

public theorem fr494_hist_fold_observation {K : Type} (entries table : FiniteWeightedTable K)
    (observe : K → Int) :
    weightedTableObservation (entries.foldl markedTowerHistogramAddEntry table) observe=
      weightedTableObservation table observe+weightedTableObservation entries observe := by
  induction entries generalizing table with
  | nil => simp only [List.foldl_nil,weightedTableObservation,List.map_nil,List.sum_nil,Int.add_zero]
  | cons entry rest ih =>
    rw [List.foldl_cons,ih,fr494_hist_add_observation]
    change (_+_)+_= _+(entry.2*observe entry.1+_)
    exact Int.add_assoc _ _ _

theorem marked_tower_ENTIRE_literal_histogram_accumulation_observation {K : Type}
    (entries : FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (markedTowerHistogramAccumulate entries) observe=
      weightedTableObservation entries observe := by
  rw [markedTowerHistogramAccumulate,fr494_hist_fold_observation]
  exact Int.zero_add _

theorem marked_tower_ENTIRE_literal_histogram_accumulation_unique {K : Type}
    (entries : FiniteWeightedTable K) :
    ((markedTowerHistogramAccumulate entries).map Prod.fst).Nodup := by
  have fold : ∀ (table : FiniteWeightedTable K),(table.map Prod.fst).Nodup →
      ((entries.foldl markedTowerHistogramAddEntry table).map Prod.fst).Nodup := by
    intro table unique
    induction entries generalizing table with
    | nil => exact unique
    | cons entry rest ih =>
      rw [List.foldl_cons]
      apply ih
      unfold markedTowerHistogramAddEntry
      by_cases zero : entry.2=0
      · rw [ite_eq_left zero]; exact unique
      · rw [ite_eq_right zero]
        exact standalone_cfg_dictionary_write_unique _ _ unique
  exact fold [] (by simp)

theorem marked_tower_ENTIRE_literal_histogram_accumulation_read {K : Type}
    (entries : FiniteWeightedTable K) (hist : K) :
    standaloneCfgDictionaryRead (markedTowerHistogramAccumulate entries) hist=weightedTableLookup entries hist := by
  rw [standalone_cfg_dictionary_read_whole_lookup _
    (marked_tower_ENTIRE_literal_histogram_accumulation_unique entries)]
  exact marked_tower_ENTIRE_literal_histogram_accumulation_observation entries _

/-- Ordered histogram keys, in the actual native ancestor-depth order. -/
def markedTowerHistogramVector (depth : Nat) (hist : Fin depth → Nat) : List Nat :=
  (finListing depth).elements.map hist

def markedTowerHistogramFromRow (depth : Nat) (row : List Nat) : Fin depth → Nat :=
  fun i => row.getD i.val 0

theorem marked_tower_ENTIRE_histogram_row_vector_inverse (depth : Nat) (row : List Nat)
    (length : row.length=depth) :
    markedTowerHistogramVector depth (markedTowerHistogramFromRow depth row)=row := by
  apply List.ext_getElem
  · rw [markedTowerHistogramVector,List.length_map,fin_listing_length,length]
  · intro n _ inside
    simp only [markedTowerHistogramVector,markedTowerHistogramFromRow,finListing,
      List.getElem_map,List.getElem_finRange]
    exact (List.getElem_eq_getD 0).symm

theorem marked_tower_ENTIRE_histogram_vector_row_inverse (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerHistogramFromRow depth (markedTowerHistogramVector depth hist)=hist := by
  funext i
  unfold markedTowerHistogramFromRow
  have within : i.val<(markedTowerHistogramVector depth hist).length := by
    rw [markedTowerHistogramVector,List.length_map,fin_listing_length]; exact i.isLt
  rw [←List.getElem_eq_getD (h:=within)]
  simp only [markedTowerHistogramVector,finListing,List.getElem_map,List.getElem_finRange]
  exact congrArg hist (Fin.ext rfl)

public theorem fr494_hist_row_key_iff (depth : Nat) (row : List Nat) (length : row.length=depth)
    (hist : Fin depth → Nat) :
    markedTowerHistogramFromRow depth row=hist ↔ row=markedTowerHistogramVector depth hist := by
  constructor
  · intro same
    exact (marked_tower_ENTIRE_histogram_row_vector_inverse depth row length).symm.trans
      (congrArg (markedTowerHistogramVector depth) same)
  · intro same
    rw [same,marked_tower_ENTIRE_histogram_vector_row_inverse]

/-- The literal _sc_hists iterator and its sequential-binomial weights. -/
noncomputable def markedTowerNativeHardHistogramEntries (hard depth : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  (standaloneValidHeaderSelfcoreHistOptions hard depth).map (fun entry =>
    (markedTowerHistogramFromRow depth entry.1,(entry.2 : Int)))

noncomputable def markedTowerNativeHardHistogramDictionary (hard depth : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  markedTowerHistogramAccumulate (markedTowerNativeHardHistogramEntries hard depth)

/-- At every positive native depth, the actual complete histogram iterator has
    the all-query hard population coefficient, including absent signatures. -/
theorem marked_tower_ENTIRE_native_hard_histogram_lookup (hard depth : Nat) (positive : 0<depth)
    (hist : Fin depth → Nat) :
    weightedTableLookup (markedTowerNativeHardHistogramEntries hard depth) hist=
      (numericColorPopulationCoefficient hard (finListing depth).elements hist : Int) := by
  unfold markedTowerNativeHardHistogramEntries
  rw [standalone_valid_header_selfcore_hist_options_WHOLE_ordered_weights hard depth positive]
  unfold weightedTableLookup weightedTableObservation
  rw [List.map_map,List.map_map]
  let vector := markedTowerHistogramVector depth hist
  have keys : ∀ row∈numericWeakCompositions depth hard,
      markedTowerHistogramFromRow depth row=hist ↔ row=vector := by
    intro row member
    exact fr494_hist_row_key_iff depth row ((numeric_weak_compositions_mem depth hard row).mp member).1 hist
  have terms : (numericWeakCompositions depth hard).map (fun row =>
      (numericSequentialMultinomial hard row : Int)*
        (if markedTowerHistogramFromRow depth row=hist then 1 else 0))=
      (numericWeakCompositions depth hard).map (fun row =>
        if row=vector then (numericSequentialMultinomial hard vector : Int) else 0) := by
    apply List.map_congr_left
    intro row member
    by_cases same : row=vector
    · rw [ite_eq_left ((keys row member).mpr same),ite_eq_left same,Int.mul_one,same]
    · rw [ite_eq_right (fun equal => same ((keys row member).mp equal)),ite_eq_right same,Int.mul_zero]
  change (numericWeakCompositions depth hard |>.map (fun row =>
    (numericSequentialMultinomial hard row : Int)*(if markedTowerHistogramFromRow depth row=hist then 1 else 0))).sum=_
  rw [terms,←numeric_population_sequential_coefficient_exact]
  unfold numericPopulationSequentialCoefficient
  by_cases sum : vector.sum=hard
  · have member : vector∈numericWeakCompositions depth hard :=
      (numeric_weak_compositions_mem depth hard vector).mpr
        ⟨by change ((finListing depth).elements.map hist).length=depth
            rw [List.length_map,fin_listing_length],sum⟩
    rw [sum_map_single_integer (numeric_weak_compositions_nodup depth hard) vector member]
    exact (congrArg (fun n : Nat => (n : Int)) (ite_eq_left sum)).symm
  · have empty : (numericWeakCompositions depth hard).map (fun row =>
        if row=vector then (numericSequentialMultinomial hard vector : Int) else 0)=
        (numericWeakCompositions depth hard).map (fun _ => 0) := by
      apply List.map_congr_left
      intro row member
      apply ite_eq_right
      intro same
      exact sum (same ▸ ((numeric_weak_compositions_mem depth hard row).mp member).2)
    rw [empty,sum_map_zero_integer]
    exact (congrArg (fun n : Nat => (n : Int)) (ite_eq_right sum)).symm

theorem marked_tower_ENTIRE_native_hard_histogram_dictionary_read (hard depth : Nat) (positive : 0<depth)
    (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeHardHistogramDictionary hard depth) hist=
      (numericColorPopulationCoefficient hard (finListing depth).elements hist : Int) := by
  rw [markedTowerNativeHardHistogramDictionary,marked_tower_ENTIRE_literal_histogram_accumulation_read]
  exact marked_tower_ENTIRE_native_hard_histogram_lookup hard depth positive hist

/-- Shift every actual hard histogram by the child-inherited histogram. -/
noncomputable def markedTowerHistogramShift (depth : Nat) (inherited : Fin depth → Nat)
    (table : FiniteWeightedTable (Fin depth → Nat)) : FiniteWeightedTable (Fin depth → Nat) :=
  weightedTablePushforward (fun hist j => inherited j+hist j) table

public theorem fr494_histogram_shift_lookup (depth : Nat) (inherited hist : Fin depth → Nat)
    (table : FiniteWeightedTable (Fin depth → Nat)) :
    weightedTableLookup (markedTowerHistogramShift depth inherited table) hist=
      if ∀ j,inherited j≤hist j then weightedTableLookup table (fun j => hist j-inherited j) else 0 := by
  unfold markedTowerHistogramShift weightedTableLookup
  rw [weighted_table_pushforward_observation]
  by_cases within : ∀ j,inherited j≤hist j
  · rw [ite_eq_left within]
    unfold weightedTableObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    have same : (fun j => inherited j+entry.1 j)=hist ↔ entry.1=(fun j => hist j-inherited j) := by
      constructor
      · intro equal
        funext j
        have coordinate := congrArg (fun h : Fin depth → Nat => h j) equal
        omega
      · intro equal
        funext j
        have coordinate := congrArg (fun h : Fin depth → Nat => h j) equal
        have bound := within j
        omega
    simp only [same]
  · rw [ite_eq_right within]
    unfold weightedTableObservation
    have zero : table.map (fun entry => entry.2*(if (fun j => inherited j+entry.1 j)=hist then (1 : Int) else 0))=
        table.map (fun _ => 0) := by
      apply List.map_congr_left
      intro entry _
      have different : (fun j => inherited j+entry.1 j)≠hist := by
        intro equal
        apply within
        intro j
        have coordinate := congrArg (fun h : Fin depth → Nat => h j) equal
        omega
      rw [ite_eq_right different,Int.mul_zero]
    rw [zero,sum_map_zero_integer]


/-- Sum EVERY child's inherited FULL coordinates in the actual roster order. -/
noncomputable def markedTowerNumericWChildPrefix {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat)
    (signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth) : Fin depth → Nat :=
  fun j => ((finListing loop.children.length).elements.map (fun i => (signatures i j.castSucc).val)).sum

noncomputable def markedTowerNumericWChildPrefixEntries {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (free proper depth : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) : FiniteWeightedTable (Fin depth → Nat) :=
  (markedTowerNumericWSparseChildSignatureStock loop depth).map (fun signatures =>
    (markedTowerNumericWChildPrefix loop depth signatures,
      markedTowerNumericChildRemainingPoolProduct (finListing loop.children.length).elements free proper
        (markedTowerNumericReturnedProfileRow loop) (fun i =>
          let row := markedTowerNumericReturnedProfileRow loop i
          (((if row.2.2 then row.2.1 else 1)*
            markedTowerNumericWSparseGetter row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val) : Nat) : Int)*
            markedTowerNumericWChildSignatureLift loop depth inputs signatures i)))

noncomputable def markedTowerNumericWChildPrefixDictionary {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (free proper depth : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) : FiniteWeightedTable (Fin depth → Nat) :=
  markedTowerHistogramAccumulate (markedTowerNumericWChildPrefixEntries loop free proper depth inputs)

/-- Literal additive dictionary construction: coalesce emitted child prefixes,
    shift all native hard histograms, multiply weights and add equal final keys. -/
noncomputable def markedTowerNumericWPrefixHardDictionary {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (free proper depth hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) : FiniteWeightedTable (Fin depth → Nat) :=
  markedTowerHistogramAccumulate (weightedTableBind
    (markedTowerNumericWChildPrefixDictionary loop free proper depth inputs) (fun inherited =>
      markedTowerHistogramShift depth inherited (markedTowerNativeHardHistogramDictionary hard depth)))

theorem marked_tower_numeric_W_ENTIRE_prefix_hard_dictionary_unique
    {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (free proper depth hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) :
    ((markedTowerNumericWPrefixHardDictionary loop free proper depth hard inputs).map Prod.fst).Nodup :=
  marked_tower_ENTIRE_literal_histogram_accumulation_unique _

public theorem fr494_shift_native_hard_dictionary_lookup (hard depth : Nat) (positive : 0<depth)
    (inherited hist : Fin depth → Nat) :
    weightedTableLookup (markedTowerHistogramShift depth inherited
      (markedTowerNativeHardHistogramDictionary hard depth)) hist=
      if ∀ j,inherited j≤hist j then
        (numericColorPopulationCoefficient hard (finListing depth).elements (fun j => hist j-inherited j) : Int) else 0 := by
  rw [fr494_histogram_shift_lookup]
  by_cases within : ∀ j,inherited j≤hist j
  · rw [ite_eq_left within,ite_eq_left within]
    unfold weightedTableLookup markedTowerNativeHardHistogramDictionary
    rw [marked_tower_ENTIRE_literal_histogram_accumulation_observation]
    exact marked_tower_ENTIRE_native_hard_histogram_lookup hard depth positive _
  · rw [ite_eq_right within,ite_eq_right within]

/-- Genuine literal prefix/hard-histogram dictionary reads equal the complete
    child-signature convolution for EVERY positive-depth query, absent or not. -/
theorem marked_tower_numeric_W_ENTIRE_prefix_hard_dictionary_read
    {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) (hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) :
    standaloneCfgDictionaryRead (markedTowerNumericWPrefixHardDictionary loop free proper depth hard inputs) hist=
      markedTowerNumericWSparseChildConvolution loop free proper depth hist hard inputs := by
  unfold markedTowerNumericWPrefixHardDictionary
  rw [marked_tower_ENTIRE_literal_histogram_accumulation_read,weighted_table_bind_lookup]
  unfold markedTowerNumericWChildPrefixDictionary
  rw [marked_tower_ENTIRE_literal_histogram_accumulation_observation]
  unfold markedTowerNumericWChildPrefixEntries weightedTableObservation markedTowerNumericWSparseChildConvolution
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro signatures _
  change _*weightedTableLookup (markedTowerHistogramShift depth (markedTowerNumericWChildPrefix loop depth signatures)
    (markedTowerNativeHardHistogramDictionary hard depth)) hist=_
  rw [fr494_shift_native_hard_dictionary_lookup hard depth positive]
  unfold markedTowerOrderedNumericSignatureHardResidual markedTowerNumericWChildPrefix
  by_cases within : ∀ j,((finListing loop.children.length).elements.map (fun i => (signatures i j.castSucc).val)).sum≤hist j
  · rw [ite_eq_left within,ite_eq_left within]
    exact Int.mul_comm _ _
  · rw [ite_eq_right within,ite_eq_right within,Int.natCast_zero,Int.mul_zero,Int.zero_mul]

/-- The same literal dictionary retains ALL FULL child signatures, through
    the proved sparse zero-omission bridge, on the original independent roster. -/
theorem marked_tower_numeric_W_ENTIRE_prefix_hard_dictionary_complete_convolution
    {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) (hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) :
    standaloneCfgDictionaryRead (markedTowerNumericWPrefixHardDictionary loop free proper depth hard inputs) hist=
      markedTowerNumericWRemainingPoolChildConvolution markedTowerNumericWSizeEvaluator
        loop free proper depth hist hard inputs :=
  (marked_tower_numeric_W_ENTIRE_prefix_hard_dictionary_read loop free proper depth positive hist hard inputs).trans
    (marked_tower_numeric_W_ENTIRE_sparse_child_convolution_exact loop free proper depth hist hard inputs).symm

/-- Every literal native FULL key uses its genuine dictionary read. Signed
    multiplication and its existing per-key toNat conversion are retained. -/
noncomputable def markedTowerNumericWDictionaryFULLKeyCoefficient {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((markedTowerOrderedNumericFullKeyListing loop).elements.map (fun key =>
    ((markedTowerOrderedNumericFullKeyNativeCoefficient loop key : Int)*
      standaloneCfgDictionaryRead (markedTowerNumericWPrefixHardDictionary loop free proper depth
        (key.2.val-levelChildDegreeWordShots key.1)
        (markedTowerOrderedNumericFullKeySourceInputs loop key)) hist).toNat)).sum

theorem marked_tower_numeric_W_ENTIRE_dictionary_ALL_FULL_key_coefficient
    {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) :
    markedTowerNumericWDictionaryFULLKeyCoefficient loop free proper depth hist=
      markedTowerNumericWRemainingPoolFULLKeyCoefficient markedTowerNumericWSizeEvaluator loop free proper depth hist := by
  unfold markedTowerNumericWDictionaryFULLKeyCoefficient markedTowerNumericWRemainingPoolFULLKeyCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [marked_tower_numeric_W_ENTIRE_prefix_hard_dictionary_complete_convolution loop free proper depth positive]

noncomputable def markedTowerNumericWDictionaryFULLSignatureTerm
    (size marks : Nat) (entryMarked : Bool)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked))
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if ∀ row ∈ loop.children,0<row.2.1 then
    markedTowerNumericWParentLabelFactor size marks entryMarked loop.sigma loop.sing*
      markedTowerNumericWDictionaryFULLKeyCoefficient loop
        (size-marks-(loop.sing+bitValue (!entryMarked))) (marks-bitValue entryMarked-loop.sigma) depth hist
  else 0

noncomputable def markedTowerNumericWDictionaryRawFULLSignatureTerm
    (size marks : Nat) (entryMarked : Bool) (code : Nat×Nat×List MarkedTowerNumericChildRow)
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if valid : MarkedTowerReturnedArithmeticLoopCandidateValid
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) code then
    markedTowerNumericWDictionaryFULLSignatureTerm size marks entryMarked
      (markedTowerReturnedArithmeticLoopFromRaw ⟨code,valid⟩) depth hist else 0

noncomputable def markedTowerNumericWDictionaryDynamicNumerator
    (size marks : Nat) (entryMarked : Bool) (sigma j sing depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((markedTowerNumericWChildRowIteration j (size-1-sigma-sing) (marks-bitValue entryMarked-sigma)).map
    (fun rows => markedTowerNumericWDictionaryRawFULLSignatureTerm size marks entryMarked (sing,sigma,rows) depth hist)).sum

noncomputable def markedTowerNumericWDictionaryDynamicStep
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size then
    ((List.range (marks-bitValue entryMarked+1)).map (fun sigma =>
      ((List.range (marks-bitValue entryMarked+1)).map (fun j =>
        ((List.range size).map (fun sing =>
          markedTowerNumericWDictionaryDynamicNumerator size marks entryMarked sigma j sing depth hist / Factorial j)).sum)).sum)).sum
  else 0

theorem marked_tower_numeric_W_ENTIRE_dictionary_dynamic_numerator
    (size marks : Nat) (entryMarked : Bool) (sigma j sing depth : Nat) (positive : 0<depth)
    (hist : Fin depth → Nat) :
    markedTowerNumericWDictionaryDynamicNumerator size marks entryMarked sigma j sing depth hist=
      markedTowerNumericWDynamicOrderedRowNumerator markedTowerNumericWSizeEvaluator
        size marks entryMarked sigma j sing depth hist := by
  unfold markedTowerNumericWDictionaryDynamicNumerator markedTowerNumericWDynamicOrderedRowNumerator
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  unfold markedTowerNumericWDictionaryRawFULLSignatureTerm markedTowerNumericWRemainingPoolRawFULLSignatureTerm
  by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid
      (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) (sing,sigma,rows)
  · rw [dite_eq_left valid,dite_eq_left valid]
    unfold markedTowerNumericWDictionaryFULLSignatureTerm markedTowerNumericWRemainingPoolFULLSignatureTerm
    by_cases marked : ∀ row∈(markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩).children,0<row.2.1
    · rw [ite_eq_left marked,ite_eq_left marked,
        marked_tower_numeric_W_ENTIRE_dictionary_ALL_FULL_key_coefficient _ _ _ depth positive]
    · rw [ite_eq_right marked,ite_eq_right marked]
  · rw [dite_eq_right valid,dite_eq_right valid]

theorem marked_tower_numeric_W_ENTIRE_dictionary_dynamic_step
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) :
    markedTowerNumericWDictionaryDynamicStep size marks entryMarked depth hist=
      markedTowerNumericWDynamicChildStep markedTowerNumericWSizeEvaluator size marks entryMarked depth hist := by
  unfold markedTowerNumericWDictionaryDynamicStep markedTowerNumericWDynamicChildStep
  by_cases validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size
  · rw [ite_eq_left validState,ite_eq_left validState]
    apply congrArg List.sum
    apply List.map_congr_left
    intro sigma _
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    apply congrArg List.sum
    apply List.map_congr_left
    intro sing _
    rw [marked_tower_numeric_W_ENTIRE_dictionary_dynamic_numerator size marks entryMarked sigma j sing depth positive]
  · rw [ite_eq_right validState,ite_eq_right validState]

/-- Entire native numerators remain exact multiples of J! after actual
    prefix/hard dictionary construction, before their literal division. -/
theorem marked_tower_numeric_W_ENTIRE_dictionary_group_exact_factorial_divisibility
    (size marks : Nat) (entryMarked : Bool)
    (validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size)
    (sigma j sing depth : Nat) (hist : Fin (depth+1) → Nat)
    (sigmaBound : sigma<marks-bitValue entryMarked+1)
    (arityBound : j<marks-bitValue entryMarked+1) :
    ∃ q,markedTowerNumericWDictionaryDynamicNumerator size marks entryMarked sigma j sing (depth+1) hist=q*Factorial j := by
  rw [marked_tower_numeric_W_ENTIRE_dictionary_dynamic_numerator size marks entryMarked sigma j sing (depth+1) (by omega)]
  exact marked_tower_numeric_W_ENTIRE_dynamic_group_exact_factorial_divisibility
    size marks entryMarked validState sigma j sing depth hist sigmaBound arityBound

/-- BOTH original mixed-stock maps and BOTH original pointed SOURCE maps join
    the ENTIRE graph census to literal prefix/hard dictionary accumulation and
    every dynamic row/FULL-key group with exact terminal J! division. -/
theorem marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_dictionary_W_evaluation
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let mixed := markedTowerOriginalMixedEntrySignatureLabels vertices entry marks depth hist
    let source := markedTowerOriginalFullSignatureALLProfilesSourceLabels
      (optionListing vertices) (some entry) (markedTowerReturnedPointedCellMarks entry marks) none depth hist
    (∀ original,mixed.backward (mixed.forward original)=original) ∧
    (∀ numeric,mixed.forward (mixed.backward numeric)=numeric) ∧
    (∀ graph,source.backward (source.forward graph)=graph) ∧
    (∀ code,source.forward (source.backward code)=code) ∧
    finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩=
      markedTowerNumericWDictionaryDynamicStep vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist := by
  rw [marked_tower_numeric_W_ENTIRE_dictionary_dynamic_step _ _ _ (depth+1) (by omega)]
  exact marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_dynamic_child_evaluation
    vertices entry marks depth hist

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

public def fr495_pi_head_iso (n : Nat) (B : Fin (n+1) → Type) :
    LabelIso (∀ i,B i) (B 0 × (∀ i : Fin n,B i.succ)) where
  forward f := (f 0,fun i => f i.succ)
  backward pair := Fin.cases pair.1 pair.2
  left_inverse f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inverse pair := by
    apply Prod.ext
    · rfl
    · funext i; rfl

public theorem fr495_pi_head_sum (n : Nat) (B : Fin (n+1) → Type)
    (fibers : ∀ i,FiniteListing (B i)) (weight : (∀ i,B i) → Int) :
    ((generalPiListing (finListing (n+1)) fibers).elements.map weight).sum=
      ((fibers 0).elements.map (fun first =>
        ((generalPiListing (finListing n) (fun i => fibers i.succ)).elements.map
          (fun rest => weight (Fin.cases first rest))).sum)).sum := by
  let iso := (fr495_pi_head_iso n B).symm
  have reindex := weighted_sum_relabel_integer
    (productListing (fibers 0) (generalPiListing (finListing n) (fun i => fibers i.succ)))
    (generalPiListing (finListing (n+1)) fibers) iso
    (fun pair => weight (Fin.cases pair.1 pair.2)) weight (fun _ => rfl)
  exact reindex.symm.trans (weighted_product_sum_integer _ _ _)

public theorem fr495_sum_filter_zero {I : Type} (rows : List I) (keep : I → Bool) (weight : I → Int)
    (zero : ∀ i∈rows,keep i=false → weight i=0) :
    ((rows.filter keep).map weight).sum=(rows.map weight).sum := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    have tail := ih (fun k member => zero k (List.mem_cons_of_mem i member))
    cases chosen : keep i with
    | false => simp only [List.filter_cons,chosen,List.map_cons,List.sum_cons,
        zero i List.mem_cons_self chosen,Int.zero_add,tail,Bool.false_eq_true,ite_false]
    | true => simp only [List.filter_cons,chosen,List.map_cons,List.sum_cons,tail,ite_true]

/-- Literal sparse child items, remaining-pool binomials, entry choice and the
    native prefix/lift guards. Each key is the child's inherited prefix. -/
noncomputable def markedTowerNativeChildOptions (row : MarkedTowerNumericChildRow)
    (free proper depth : Nat) (input : Nat×Bool) : FiniteWeightedTable (Fin depth → Nat) :=
  let labelFactor := Binomial free (row.1-row.2.1)*Binomial proper row.2.1*
    (if row.2.2 then row.2.1 else 1)
  if labelFactor=0 then [] else
    (markedTowerNumericWSparseTable row.1 row.2.1 row.2.2 (depth+1)).flatMap (fun entry =>
      let inherited := markedTowerFullExitSignaturePrefix depth entry.1
      if (0<inherited ↔ input.2=true) then
        let lift := standaloneSelfcoreLift input.1 inherited (entry.1 (Fin.last depth))
        if lift=0 then [] else [(fun j => entry.1 j.castSucc,(labelFactor : Int)*(entry.2 : Int)*lift)]
      else [])

noncomputable def markedTowerNativeChildFullWeight (row : MarkedTowerNumericChildRow)
    (free proper depth : Nat) (input : Nat×Bool) (signature : Fin (depth+1) → Nat) : Int :=
  ((Binomial free (row.1-row.2.1)*Binomial proper row.2.1*
    (if row.2.2 then row.2.1 else 1) : Nat) : Int)*
    (markedTowerNumericWSizeEvaluator row.1 row.2.1 row.2.2 (depth+1) signature : Int)*
    (if (0<markedTowerFullExitSignaturePrefix depth signature ↔ input.2=true) then
      standaloneSelfcoreLift input.1 (markedTowerFullExitSignaturePrefix depth signature)
        (signature (Fin.last depth)) else 0)

public theorem fr495_child_options_item (row : MarkedTowerNumericChildRow)
    (free proper depth : Nat) (input : Nat×Bool) (entry : (Fin (depth+1) → Nat)×Nat)
    (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation
      (let inherited := markedTowerFullExitSignaturePrefix depth entry.1
       if (0<inherited ↔ input.2=true) then
         let lift := standaloneSelfcoreLift input.1 inherited (entry.1 (Fin.last depth))
         if lift=0 then [] else [(fun j => entry.1 j.castSucc,
           ((Binomial free (row.1-row.2.1)*Binomial proper row.2.1*
             (if row.2.2 then row.2.1 else 1) : Nat) : Int)*(entry.2 : Int)*lift)]
       else []) observe=
      (((Binomial free (row.1-row.2.1)*Binomial proper row.2.1*
         (if row.2.2 then row.2.1 else 1) : Nat) : Int)*(entry.2 : Int)*
       (if (0<markedTowerFullExitSignaturePrefix depth entry.1 ↔ input.2=true) then
         standaloneSelfcoreLift input.1 (markedTowerFullExitSignaturePrefix depth entry.1)
           (entry.1 (Fin.last depth)) else 0))*observe (fun j => entry.1 j.castSucc) := by
  dsimp only
  by_cases gate : (0<markedTowerFullExitSignaturePrefix depth entry.1 ↔ input.2=true)
  · rw [ite_eq_left gate,ite_eq_left gate]
    by_cases zero : standaloneSelfcoreLift input.1 (markedTowerFullExitSignaturePrefix depth entry.1)
        (entry.1 (Fin.last depth))=0
    · rw [ite_eq_left zero,zero,Int.mul_zero,Int.zero_mul]; rfl
    · rw [ite_eq_right zero]
      simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
  · rw [ite_eq_right gate,ite_eq_right gate,Int.mul_zero,Int.zero_mul]; rfl

/-- Every sparse .items loop, including its literal zero skips, agrees with the
    complete finite signature box for every observation, also at depth zero. -/
theorem marked_tower_native_ENTIRE_child_options_observation (row : MarkedTowerNumericChildRow)
    (free proper depth : Nat) (input : Nat×Bool) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeChildOptions row free proper depth input) observe=
      ((markedTowerNumericWFullSignatureBox row.1 (depth+1)).elements.map (fun signature =>
        markedTowerNativeChildFullWeight row free proper depth input (fun j => (signature j).val)*
          observe (fun j => (signature j.castSucc).val))).sum := by
  unfold markedTowerNativeChildOptions
  by_cases zero : Binomial free (row.1-row.2.1)*Binomial proper row.2.1*
      (if row.2.2 then row.2.1 else 1)=0
  · rw [ite_eq_left zero]
    symm
    have weights : (fun signature : Fin (depth+1) → Fin (row.1+2) =>
        markedTowerNativeChildFullWeight row free proper depth input (fun j => (signature j).val)*
          observe (fun j => (signature j.castSucc).val))=(fun _ => 0) := by
      funext signature
      unfold markedTowerNativeChildFullWeight
      rw [zero,Int.natCast_zero,Int.zero_mul,Int.zero_mul,Int.zero_mul]
    rw [weights,sum_map_zero_integer]
    rfl
  · rw [ite_eq_right zero]
    unfold weightedTableObservation
    rw [flat_map_weight_sum_integer]
    have items := List.map_congr_left (fun entry (_ : entry∈markedTowerNumericWSparseTable row.1 row.2.1 row.2.2 (depth+1)) =>
      fr495_child_options_item row free proper depth input entry observe)
    dsimp only [weightedTableObservation] at items
    rw [items]
    unfold markedTowerNumericWSparseTable
    rw [fr495_sum_filter_zero]
    · rw [List.map_map]
      rfl
    · intro entry _ omitted
      have empty : entry.2=0 := by
        have rejected : ¬entry.2≠0 := of_decide_eq_false omitted
        exact Classical.byContradiction rejected
      rw [empty,Int.natCast_zero,Int.mul_zero,Int.zero_mul,Int.zero_mul]

/-- Head-to-tail native sparse child iteration on the actual ordered roster. -/
noncomputable def markedTowerNativeOrderedChildEntries (depth : Nat) :
    (n : Nat) → (Fin n → MarkedTowerNumericChildRow) → (Fin n → Nat×Bool) →
      Nat → Nat → FiniteWeightedTable (Fin depth → Nat)
  | 0,_,_,_,_ => [(fun _ => 0,1)]
  | n+1,profile,inputs,free,proper =>
    weightedTableBind (markedTowerNativeChildOptions (profile 0) free proper depth (inputs 0))
      (fun inherited => markedTowerHistogramShift depth inherited
        (markedTowerNativeOrderedChildEntries depth n (fun i => profile i.succ) (fun i => inputs i.succ)
          (free-((profile 0).1-(profile 0).2.1)) (proper-(profile 0).2.1)))

noncomputable def markedTowerNativeOrderedChildBulk (depth n : Nat)
    (profile : Fin n → MarkedTowerNumericChildRow) (inputs : Fin n → Nat×Bool)
    (free proper : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  ((generalPiListing (finListing n) (fun i => markedTowerNumericWFullSignatureBox (profile i).1 (depth+1))).elements.map
    (fun signatures =>
      (fun j => ((finListing n).elements.map (fun i => (signatures i j.castSucc).val)).sum,
       markedTowerNumericChildRemainingPoolProduct (finListing n).elements free proper profile (fun i =>
         (((if (profile i).2.2 then (profile i).2.1 else 1)*
           markedTowerNumericWSizeEvaluator (profile i).1 (profile i).2.1 (profile i).2.2 (depth+1)
             (fun j => (signatures i j).val) : Nat) : Int)*
           (if (0<markedTowerFullExitSignaturePrefix depth (fun j => (signatures i j).val) ↔ (inputs i).2=true) then
             standaloneSelfcoreLift (inputs i).1
               (markedTowerFullExitSignaturePrefix depth (fun j => (signatures i j).val))
               (signatures i (Fin.last depth)).val else 0)))))

public theorem fr495_remaining_product_map {I J : Type} (rows : List I) (map : I → J)
    (free proper : Nat) (profile : J → MarkedTowerNumericChildRow) (weight : J → Int) :
    markedTowerNumericChildRemainingPoolProduct (rows.map map) free proper profile weight=
      markedTowerNumericChildRemainingPoolProduct rows free proper (fun i => profile (map i)) (fun i => weight (map i)) := by
  induction rows generalizing free proper with
  | nil => rfl
  | cons i rows ih =>
    simp only [List.map_cons,markedTowerNumericChildRemainingPoolProduct,ih]

public theorem fr495_bulk_weight_head (depth n : Nat)
    (profile : Fin (n+1) → MarkedTowerNumericChildRow) (inputs : Fin (n+1) → Nat×Bool)
    (free proper : Nat)
    (signatures : ∀ i : Fin (n+1),Fin (depth+1) → Fin ((profile i).1+2)) :
    markedTowerNumericChildRemainingPoolProduct (finListing (n+1)).elements free proper profile (fun i =>
      (((if (profile i).2.2 then (profile i).2.1 else 1)*
        markedTowerNumericWSizeEvaluator (profile i).1 (profile i).2.1 (profile i).2.2 (depth+1)
          (fun j => (signatures i j).val) : Nat) : Int)*
        (if (0<markedTowerFullExitSignaturePrefix depth (fun j => (signatures i j).val) ↔ (inputs i).2=true) then
          standaloneSelfcoreLift (inputs i).1 (markedTowerFullExitSignaturePrefix depth (fun j => (signatures i j).val))
            (signatures i (Fin.last depth)).val else 0))=
      markedTowerNativeChildFullWeight (profile 0) free proper depth (inputs 0) (fun j => (signatures 0 j).val)*
      markedTowerNumericChildRemainingPoolProduct (finListing n).elements
        (free-((profile 0).1-(profile 0).2.1)) (proper-(profile 0).2.1) (fun i => profile i.succ) (fun i =>
      (((if (profile i.succ).2.2 then (profile i.succ).2.1 else 1)*
        markedTowerNumericWSizeEvaluator (profile i.succ).1 (profile i.succ).2.1 (profile i.succ).2.2 (depth+1)
          (fun j => (signatures i.succ j).val) : Nat) : Int)*
        (if (0<markedTowerFullExitSignaturePrefix depth (fun j => (signatures i.succ j).val) ↔ (inputs i.succ).2=true) then
          standaloneSelfcoreLift (inputs i.succ).1 (markedTowerFullExitSignaturePrefix depth (fun j => (signatures i.succ j).val))
            (signatures i.succ (Fin.last depth)).val else 0)) := by
  change markedTowerNumericChildRemainingPoolProduct (List.finRange (n+1)) _ _ _ _=_
  rw [List.finRange_succ,markedTowerNumericChildRemainingPoolProduct,fr495_remaining_product_map]
  unfold markedTowerNativeChildFullWeight
  simp only [Int.natCast_mul]
  ac_rfl

/-- The actual head-to-tail sparse recursion has exactly the entire original
    ordered FULL-signature stock, at every depth and for every observation. -/
theorem marked_tower_native_ENTIRE_ordered_child_recursion_observation
    (depth n : Nat) (profile : Fin n → MarkedTowerNumericChildRow) (inputs : Fin n → Nat×Bool)
    (free proper : Nat) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeOrderedChildEntries depth n profile inputs free proper) observe=
      weightedTableObservation (markedTowerNativeOrderedChildBulk depth n profile inputs free proper) observe := by
  induction n generalizing free proper observe with
  | zero =>
    have populated : ∀ i : Fin 0,Nonempty (Fin (depth+1) → Fin ((profile i).1+2)) := fun i => Fin.elim0 i
    simp only [markedTowerNativeOrderedChildEntries,markedTowerNativeOrderedChildBulk,
      weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,Int.one_mul,
      generalPiListing,dite_eq_left populated,piListing,finListing,List.finRange_zero,piCandidates,
      markedTowerNumericChildRemainingPoolProduct]
  | succ n ih =>
    rw [markedTowerNativeOrderedChildEntries,weighted_table_bind_observation]
    have branches : ∀ inherited : Fin depth → Nat,
        weightedTableObservation
          (markedTowerHistogramShift depth inherited
            (markedTowerNativeOrderedChildEntries depth n (fun i => profile i.succ) (fun i => inputs i.succ)
              (free-((profile 0).1-(profile 0).2.1)) (proper-(profile 0).2.1))) observe=
        weightedTableObservation
          (markedTowerNativeOrderedChildBulk depth n (fun i => profile i.succ) (fun i => inputs i.succ)
            (free-((profile 0).1-(profile 0).2.1)) (proper-(profile 0).2.1))
          (fun rest => observe (fun j => inherited j+rest j)) := by
      intro inherited
      rw [markedTowerHistogramShift,weighted_table_pushforward_observation]
      exact ih _ _ _ _ _
    rw [weighted_table_observation_congr _ _ _ branches,
      marked_tower_native_ENTIRE_child_options_observation]
    unfold markedTowerNativeOrderedChildBulk weightedTableObservation
    simp only [List.map_map,Function.comp_def]
    rw [fr495_pi_head_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro first _
    rw [←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro rest _
    rw [fr495_bulk_weight_head]
    have prefixes : (fun j : Fin depth =>
        ((finListing (n+1)).elements.map (fun i => ((Fin.cases (motive := fun i => Fin (depth+1) → Fin ((profile i).1+2)) first rest) i j.castSucc).val)).sum)=
        (fun j => (first j.castSucc).val+
          ((finListing n).elements.map (fun i => (rest i j.castSucc).val)).sum) := by
      funext j
      change ((List.finRange (n+1)).map _).sum=_
      rw [List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
      rfl
    rw [prefixes]
    simp only [Fin.cases_zero,Fin.cases_succ]
    rw [Int.mul_assoc]
    rfl

/-- The same sparse child schedule on a literal fixed row word. -/
noncomputable def markedTowerNativeFixedRowChildEntries (depth : Nat) :
    List MarkedTowerNumericChildRow → List (Nat×Bool) → Nat → Nat → FiniteWeightedTable (Fin depth → Nat)
  | [],_,_,_ => [(fun _ => 0,1)]
  | row::rows,inputs,free,proper =>
    weightedTableBind (markedTowerNativeChildOptions row free proper depth (inputs.headD (0,false)))
      (fun inherited => markedTowerHistogramShift depth inherited
        (markedTowerNativeFixedRowChildEntries depth rows inputs.tail (free-(row.1-row.2.1)) (proper-row.2.1)))

public theorem fr495_fixed_row_indexed (depth n : Nat)
    (profile : Fin n → MarkedTowerNumericChildRow) (inputs : Fin n → Nat×Bool) (free proper : Nat) :
    markedTowerNativeFixedRowChildEntries depth ((finListing n).elements.map profile)
      ((finListing n).elements.map inputs) free proper=
      markedTowerNativeOrderedChildEntries depth n profile inputs free proper := by
  induction n generalizing free proper with
  | zero => rfl
  | succ n ih =>
    change markedTowerNativeFixedRowChildEntries depth ((List.finRange (n+1)).map profile)
      ((List.finRange (n+1)).map inputs) free proper=_
    rw [List.finRange_succ]
    simp only [List.map_cons,List.map_map,Function.comp_def,markedTowerNativeFixedRowChildEntries,
      List.headD_cons,List.tail_cons,markedTowerNativeOrderedChildEntries]
    simp only [finListing] at ih
    rw [ih]

/-- Actual interleaving of remaining-size/mark/entry rows with each child's
    sparse W items, prefix gate, lift, and updated physical free/mark pools. -/
noncomputable def markedTowerNativeDynamicChildEntries (depth : Nat) :
    List (Nat×Bool) → Nat → Nat → Nat → FiniteWeightedTable (Fin depth → Nat)
  | [],size,proper,_ => if size=0 ∧ proper=0 then [(fun _ => 0,1)] else []
  | input::inputs,size,proper,free =>
    (List.range' 2 (size-1)).flatMap (fun childSize =>
      (List.range' 1 (min proper childSize)).flatMap (fun childMarks =>
        boolListing.elements.flatMap (fun childEntry =>
          weightedTableBind (markedTowerNativeChildOptions (childSize,childMarks,childEntry) free proper depth input)
            (fun inherited => markedTowerHistogramShift depth inherited
              (markedTowerNativeDynamicChildEntries depth inputs (size-childSize) (proper-childMarks)
                (free-(childSize-childMarks)))))))

public theorem fr495_table_flatmap_observation {I K : Type} (rows : List I)
    (table : I → FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (rows.flatMap table) observe=
      (rows.map (fun row => weightedTableObservation (table row) observe)).sum := by
  exact flat_map_weight_sum_integer rows table (fun entry => entry.2*observe entry.1)

/-- Row grouping is derived from the actual recursive interleaving; remaining
    size and marks are checked at the terminal call. Valid at every depth. -/
theorem marked_tower_native_ENTIRE_dynamic_child_row_interleaving
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeDynamicChildEntries depth inputs size proper free) observe=
      ((markedTowerNumericWChildRowIteration inputs.length size proper).map (fun rows =>
        weightedTableObservation (markedTowerNativeFixedRowChildEntries depth rows inputs free proper) observe)).sum := by
  induction inputs generalizing size proper free observe with
  | nil =>
    simp only [List.length_nil,markedTowerNativeDynamicChildEntries,markedTowerNumericWChildRowIteration]
    by_cases empty : size=0 ∧ proper=0
    · rw [ite_eq_left empty,ite_eq_left empty]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
      rfl
    · rw [ite_eq_right empty,ite_eq_right empty]; rfl
  | cons input inputs ih =>
    simp only [List.length_cons,markedTowerNativeDynamicChildEntries,markedTowerNumericWChildRowIteration]
    rw [fr495_table_flatmap_observation,flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro childSize _
    rw [fr495_table_flatmap_observation,flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro childMarks _
    rw [fr495_table_flatmap_observation,flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro childEntry _
    rw [weighted_table_bind_observation,List.map_map]
    have branches : ∀ inherited : Fin depth → Nat,
        weightedTableObservation
          (markedTowerHistogramShift depth inherited
            (markedTowerNativeDynamicChildEntries depth inputs (size-childSize) (proper-childMarks)
              (free-(childSize-childMarks)))) observe=
        ((markedTowerNumericWChildRowIteration inputs.length (size-childSize) (proper-childMarks)).map (fun rows =>
          weightedTableObservation (markedTowerNativeFixedRowChildEntries depth rows inputs
            (free-(childSize-childMarks)) (proper-childMarks)) (fun rest => observe (fun j => inherited j+rest j)))).sum := by
      intro inherited
      rw [markedTowerHistogramShift,weighted_table_pushforward_observation,ih]
    rw [weighted_table_observation_congr _ _ _ branches]
    unfold weightedTableObservation
    simp only [Function.comp_def,←sum_map_mul_left_integer]
    rw [sum_map_exchange_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    change _=weightedTableObservation
      (markedTowerNativeFixedRowChildEntries depth ((childSize,childMarks,childEntry)::rows)
        (input::inputs) free proper) observe
    rw [markedTowerNativeFixedRowChildEntries,weighted_table_bind_observation]
    simp only [List.headD_cons,List.tail_cons,markedTowerHistogramShift,weighted_table_pushforward_observation]
    simp only [weightedTableObservation,sum_map_mul_left_integer]

/-- Literal recursion with the source's running prefix and weight. The slot
    index is the number of inputs already consumed; no row stock is assumed. -/
noncomputable def markedTowerNativeChildrenRec (depth : Nat) :
    List (Nat×Bool) → Nat → Nat → Nat → (Fin depth → Nat) → Int → FiniteWeightedTable (Fin depth → Nat)
  | [],size,proper,_,acc,wacc => if size=0 ∧ proper=0 then [(acc,wacc)] else []
  | input::inputs,size,proper,free,acc,wacc =>
    (List.range' 2 (size-1)).flatMap (fun childSize =>
      (List.range' 1 (min proper childSize)).flatMap (fun childMarks =>
        boolListing.elements.flatMap (fun childEntry =>
          (markedTowerNativeChildOptions (childSize,childMarks,childEntry) free proper depth input).flatMap
            (fun entry => markedTowerNativeChildrenRec depth inputs (size-childSize) (proper-childMarks)
              (free-(childSize-childMarks)) (fun j => acc j+entry.1 j) (wacc*entry.2)))))

/-- The actual prefix and running-weight accumulator invariant, over all
    remaining populations and all queries, including the depth-zero boundary. -/
theorem marked_tower_native_ENTIRE_children_rec_accumulators
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat)
    (acc : Fin depth → Nat) (wacc : Int) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeChildrenRec depth inputs size proper free acc wacc) observe=
      wacc*weightedTableObservation (markedTowerNativeDynamicChildEntries depth inputs size proper free)
        (fun hist => observe (fun j => acc j+hist j)) := by
  induction inputs generalizing size proper free acc wacc observe with
  | nil =>
    simp only [markedTowerNativeChildrenRec,markedTowerNativeDynamicChildEntries]
    by_cases empty : size=0 ∧ proper=0
    · rw [ite_eq_left empty,ite_eq_left empty]
      simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Int.add_zero,Int.one_mul,Nat.add_zero]
    · rw [ite_eq_right empty,ite_eq_right empty]; exact (Int.mul_zero _).symm
  | cons input inputs ih =>
    simp only [markedTowerNativeChildrenRec,markedTowerNativeDynamicChildEntries]
    rw [fr495_table_flatmap_observation,fr495_table_flatmap_observation,←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro childSize _
    rw [fr495_table_flatmap_observation,fr495_table_flatmap_observation,←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro childMarks _
    rw [fr495_table_flatmap_observation,fr495_table_flatmap_observation,←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro childEntry _
    rw [fr495_table_flatmap_observation,weighted_table_bind_observation]
    unfold weightedTableObservation
    rw [←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro child _
    change weightedTableObservation
      (markedTowerNativeChildrenRec depth inputs (size-childSize) (proper-childMarks)
        (free-(childSize-childMarks)) (fun j => acc j+child.1 j) (wacc*child.2)) observe=
      wacc*(child.2*weightedTableObservation
        (markedTowerHistogramShift depth child.1
          (markedTowerNativeDynamicChildEntries depth inputs (size-childSize) (proper-childMarks)
            (free-(childSize-childMarks)))) (fun hist => observe (fun j => acc j+hist j)))
    rw [ih,markedTowerHistogramShift,weighted_table_pushforward_observation,Int.mul_assoc]
    apply congrArg (fun value => wacc*(child.2*value))
    apply weighted_table_observation_congr
    intro hist
    apply congrArg observe
    funext j
    exact Nat.add_assoc _ _ _

noncomputable def markedTowerNativeChildrenDictionary (depth : Nat)
    (inputs : List (Nat×Bool)) (size proper free : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  markedTowerHistogramAccumulate (markedTowerNativeChildrenRec depth inputs size proper free (fun _ => 0) 1)

/-- Literal res.get/add/assignment after the actual complete child recursion.
    Every observed coefficient is the entire dynamically grouped row sum. -/
theorem marked_tower_native_ENTIRE_children_dictionary_dynamic_rows
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat) (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeChildrenDictionary depth inputs size proper free) hist=
      ((markedTowerNumericWChildRowIteration inputs.length size proper).map (fun rows =>
        weightedTableLookup (markedTowerNativeFixedRowChildEntries depth rows inputs free proper) hist)).sum := by
  rw [markedTowerNativeChildrenDictionary,marked_tower_ENTIRE_literal_histogram_accumulation_read]
  unfold weightedTableLookup
  rw [marked_tower_native_ENTIRE_children_rec_accumulators]
  simp only [Nat.zero_add,Int.one_mul]
  exact marked_tower_native_ENTIRE_dynamic_child_row_interleaving depth inputs size proper free _

public theorem fr495_remaining_product_zero {I : Type} (rows : List I) (free proper : Nat)
    (profile : I → MarkedTowerNumericChildRow) (weight : I → Int) (i : I)
    (member : i∈rows) (zero : weight i=0) :
    markedTowerNumericChildRemainingPoolProduct rows free proper profile weight=0 := by
  induction rows generalizing free proper with
  | nil => cases member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with same | remains
    · subst first
      rw [markedTowerNumericChildRemainingPoolProduct,zero,Int.mul_zero,Int.zero_mul]
    · rw [markedTowerNumericChildRemainingPoolProduct,ih _ _ remains,Int.mul_zero]

public theorem fr495_ordered_bulk_original_prefix {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (free proper depth : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeOrderedChildBulk depth loop.children.length
      (markedTowerNumericReturnedProfileRow loop) inputs free proper) observe=
      weightedTableObservation (markedTowerNumericWChildPrefixEntries loop free proper depth inputs) observe := by
  unfold markedTowerNativeOrderedChildBulk markedTowerNumericWChildPrefixEntries
    markedTowerNumericWSparseChildSignatureStock weightedTableObservation
  rw [marked_tower_numeric_W_ENTIRE_sparse_getter_table_exact]
  simp only [List.map_map,Function.comp_def]
  change (((markedTowerOrderedNumericChildFullSignaturesListing loop depth).elements).map
    (fun signatures =>
      markedTowerNumericChildRemainingPoolProduct (finListing loop.children.length).elements free proper
        (markedTowerNumericReturnedProfileRow loop) (fun i =>
          (((if (markedTowerNumericReturnedProfileRow loop i).2.2 then (markedTowerNumericReturnedProfileRow loop i).2.1 else 1)*
            markedTowerNumericWSizeEvaluator (markedTowerNumericReturnedProfileRow loop i).1
              (markedTowerNumericReturnedProfileRow loop i).2.1 (markedTowerNumericReturnedProfileRow loop i).2.2
              (depth+1) (fun j => (signatures i j).val) : Nat) : Int)*
            markedTowerNumericWChildSignatureLift loop depth inputs signatures i)*
              observe (markedTowerNumericWChildPrefix loop depth signatures))).sum=_
  symm
  apply fr495_sum_filter_zero
  intro signatures _ omitted
  have rejected : ¬∀ i,markedTowerNumericWSizeEvaluator (markedTowerNumericReturnedProfileRow loop i).1
      (markedTowerNumericReturnedProfileRow loop i).2.1 (markedTowerNumericReturnedProfileRow loop i).2.2
      (depth+1) (fun j => (signatures i j).val)≠0 := of_decide_eq_false omitted
  have absent : ∃ i,markedTowerNumericWSizeEvaluator (markedTowerNumericReturnedProfileRow loop i).1
      (markedTowerNumericReturnedProfileRow loop i).2.1 (markedTowerNumericReturnedProfileRow loop i).2.2
      (depth+1) (fun j => (signatures i j).val)=0 := by
    apply Classical.byContradiction
    intro no
    exact rejected (fun i zero => no ⟨i,zero⟩)
  obtain ⟨i,zero⟩ := absent
  rw [fr495_remaining_product_zero _ _ _ _ _ i ((finListing loop.children.length).complete i)
    (by rw [zero,Nat.mul_zero,Int.natCast_zero,Int.zero_mul]),Int.zero_mul]

/-- Actual sparse per-child recursion, on EACH independently supplied original
    roster, has the protected complete physical graph-prefix interface. -/
theorem marked_tower_native_ENTIRE_actual_roster_recursion_original_prefix
    {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (inputs : Fin loop.children.length → Nat×Bool) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation
      (markedTowerNativeFixedRowChildEntries depth loop.children
        ((finListing loop.children.length).elements.map inputs) free proper) observe=
      weightedTableObservation (markedTowerNumericWChildPrefixEntries loop free proper depth inputs) observe := by
  have roster : (finListing loop.children.length).elements.map (markedTowerNumericReturnedProfileRow loop)=loop.children := by
    apply List.ext_getElem
    · simp only [List.length_map,fin_listing_length]
    · intro i first second
      simp only [markedTowerNumericReturnedProfileRow,finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast]
  have indexed := fr495_fixed_row_indexed depth loop.children.length (markedTowerNumericReturnedProfileRow loop) inputs free proper
  rw [roster] at indexed
  rw [indexed,marked_tower_native_ENTIRE_ordered_child_recursion_observation]
  exact fr495_ordered_bulk_original_prefix loop free proper depth inputs observe

/-- Coalescing the literal fixed-roster recursive emissions, then joining the
    complete native hard-histogram loop, retains every original graph factor. -/
noncomputable def markedTowerNativeRosterPrefixHardDictionary {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (free proper depth hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) : FiniteWeightedTable (Fin depth → Nat) :=
  markedTowerHistogramAccumulate (weightedTableBind
    (markedTowerHistogramAccumulate (markedTowerNativeFixedRowChildEntries depth loop.children
      ((finListing loop.children.length).elements.map inputs) free proper))
    (fun inherited => markedTowerHistogramShift depth inherited (markedTowerNativeHardHistogramDictionary hard depth)))

/-- The complete original FULL-signature convolution is computed by the actual
    recursive sparse roster schedule and native histogram/dictionary loops. -/
theorem marked_tower_native_ENTIRE_actual_roster_recursion_original_convolution
    {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) (hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) :
    standaloneCfgDictionaryRead (markedTowerNativeRosterPrefixHardDictionary loop free proper depth hard inputs) hist=
      markedTowerNumericWRemainingPoolChildConvolution markedTowerNumericWSizeEvaluator
        loop free proper depth hist hard inputs := by
  rw [←marked_tower_numeric_W_ENTIRE_prefix_hard_dictionary_complete_convolution loop free proper depth positive hist hard inputs]
  unfold markedTowerNativeRosterPrefixHardDictionary markedTowerNumericWPrefixHardDictionary
  rw [marked_tower_ENTIRE_literal_histogram_accumulation_read,marked_tower_ENTIRE_literal_histogram_accumulation_read,
    weighted_table_bind_lookup,weighted_table_bind_lookup,
    marked_tower_ENTIRE_literal_histogram_accumulation_observation]
  unfold markedTowerNumericWChildPrefixDictionary
  rw [marked_tower_ENTIRE_literal_histogram_accumulation_observation]
  exact marked_tower_native_ENTIRE_actual_roster_recursion_original_prefix loop free proper depth inputs _

public theorem fr495_fixed_rows_full_bulk (depth : Nat) (rows : List MarkedTowerNumericChildRow)
    (inputs : List (Nat×Bool)) (free proper : Nat) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeFixedRowChildEntries depth rows inputs free proper) observe=
      weightedTableObservation (markedTowerNativeOrderedChildBulk depth rows.length (fun i => rows[i.val])
        (fun i => inputs.getD i.val (0,false)) free proper) observe := by
  induction rows generalizing inputs free proper observe with
  | nil =>
    rw [←marked_tower_native_ENTIRE_ordered_child_recursion_observation]
    rfl
  | cons row rows ih =>
    rw [markedTowerNativeFixedRowChildEntries,weighted_table_bind_observation]
    have branches : ∀ inherited : Fin depth → Nat,
        weightedTableObservation
          (markedTowerHistogramShift depth inherited
            (markedTowerNativeFixedRowChildEntries depth rows inputs.tail (free-(row.1-row.2.1)) (proper-row.2.1))) observe=
        weightedTableObservation
          (markedTowerHistogramShift depth inherited
            (markedTowerNativeOrderedChildEntries depth rows.length (fun i => rows[i.val])
              (fun i => inputs.tail.getD i.val (0,false)) (free-(row.1-row.2.1)) (proper-row.2.1))) observe := by
      intro inherited
      rw [markedTowerHistogramShift,markedTowerHistogramShift,weighted_table_pushforward_observation,
        weighted_table_pushforward_observation,ih,marked_tower_native_ENTIRE_ordered_child_recursion_observation]
    rw [weighted_table_observation_congr _ _ _ branches]
    rw [←marked_tower_native_ENTIRE_ordered_child_recursion_observation]
    simp only [List.length_cons,markedTowerNativeOrderedChildEntries,Fin.val_zero,List.getElem_cons_zero]
    rw [weighted_table_bind_observation]
    have head : inputs.getD 0 (0,false)=inputs.headD (0,false) := by cases inputs <;> rfl
    rw [head]
    apply weighted_table_observation_congr
    intro inherited
    have profiles : (fun i : Fin rows.length => (row::rows)[i.succ.val])=(fun i => rows[i.val]) := by
      funext i
      rfl
    have keys : (fun i : Fin rows.length => inputs.getD i.succ.val (0,false))=
        (fun i => inputs.tail.getD i.val (0,false)) := by
      funext i
      cases inputs <;> rfl
    rw [profiles,keys]

/-- Entire literal _tt_children recursion and final res dictionary are the
    complete ALL-row/ALL-FULL-signature census, including absent queries and
    depth-zero root calls. No finite-prefix or row grammar premise occurs. -/
theorem marked_tower_native_ENTIRE_children_dictionary_ALL_rows_FULL_signatures
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat) (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeChildrenDictionary depth inputs size proper free) hist=
      ((markedTowerNumericWChildRowIteration inputs.length size proper).map (fun rows =>
        weightedTableLookup (markedTowerNativeOrderedChildBulk depth rows.length (fun i => rows[i.val])
          (fun i => inputs.getD i.val (0,false)) free proper) hist)).sum := by
  rw [marked_tower_native_ENTIRE_children_dictionary_dynamic_rows]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  exact fr495_fixed_rows_full_bulk depth rows inputs free proper _

/-- ALL FULL keys read the actual recursive sparse roster and hard-histogram
    dictionaries, retaining each genuine native outer coefficient. -/
noncomputable def markedTowerNativeRosterWFullKeyCoefficient {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (free proper depth : Nat)
    (hist : Fin depth → Nat) : Nat :=
  ((markedTowerOrderedNumericFullKeyListing loop).elements.map (fun key =>
    ((markedTowerOrderedNumericFullKeyNativeCoefficient loop key : Int)*
      standaloneCfgDictionaryRead
        (markedTowerNativeRosterPrefixHardDictionary loop free proper depth
          (key.2.val-levelChildDegreeWordShots key.1) (markedTowerOrderedNumericFullKeySourceInputs loop key)) hist).toNat)).sum

theorem marked_tower_native_ENTIRE_actual_roster_ALL_FULL_key_coefficient
    {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) :
    markedTowerNativeRosterWFullKeyCoefficient loop free proper depth hist=
      markedTowerNumericWDictionaryFULLKeyCoefficient loop free proper depth hist := by
  unfold markedTowerNativeRosterWFullKeyCoefficient markedTowerNumericWDictionaryFULLKeyCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [marked_tower_native_ENTIRE_actual_roster_recursion_original_convolution loop free proper depth positive,
    marked_tower_numeric_W_ENTIRE_prefix_hard_dictionary_complete_convolution loop free proper depth positive]

/-- Whole W census with complete dynamic row grouping and actual recursive
    sparse roster reads. Native key/row loop exchange and tmp/out remain separate. -/
noncomputable def markedTowerNativeRosterRecursiveWStep
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size then
    ((List.range (marks-bitValue entryMarked+1)).map (fun sigma =>
      ((List.range (marks-bitValue entryMarked+1)).map (fun j =>
        ((List.range size).map (fun sing =>
          ((markedTowerNumericWChildRowIteration j (size-1-sigma-sing) (marks-bitValue entryMarked-sigma)).map (fun rows =>
            if valid : MarkedTowerReturnedArithmeticLoopCandidateValid
                (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) (sing,sigma,rows) then
              let loop := markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩
              if ∀ row∈loop.children,0<row.2.1 then
                markedTowerNumericWParentLabelFactor size marks entryMarked loop.sigma loop.sing*
                  markedTowerNativeRosterWFullKeyCoefficient loop
                    (size-marks-(loop.sing+bitValue (!entryMarked))) (marks-bitValue entryMarked-loop.sigma) depth hist
              else 0
            else 0)).sum / Factorial j)).sum)).sum)).sum
  else 0

theorem marked_tower_native_ENTIRE_actual_roster_recursive_W_step
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) :
    markedTowerNativeRosterRecursiveWStep size marks entryMarked depth hist=
      markedTowerNumericWDictionaryDynamicStep size marks entryMarked depth hist := by
  unfold markedTowerNativeRosterRecursiveWStep markedTowerNumericWDictionaryDynamicStep
  by_cases validState : bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size
  · rw [ite_eq_left validState,ite_eq_left validState]
    apply congrArg List.sum
    apply List.map_congr_left
    intro sigma _
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    apply congrArg List.sum
    apply List.map_congr_left
    intro sing _
    apply congrArg (fun numerator => numerator / Factorial j)
    unfold markedTowerNumericWDictionaryDynamicNumerator
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    unfold markedTowerNumericWDictionaryRawFULLSignatureTerm
    by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid
        (size-marks-bitValue (!entryMarked)+1) (marks-bitValue entryMarked) (sing,sigma,rows)
    · rw [dite_eq_left valid,dite_eq_left valid]
      dsimp only
      unfold markedTowerNumericWDictionaryFULLSignatureTerm
      by_cases positiveChildren : ∀ row∈(markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩).children,0<row.2.1
      · rw [ite_eq_left positiveChildren,ite_eq_left positiveChildren,
          marked_tower_native_ENTIRE_actual_roster_ALL_FULL_key_coefficient _ _ _ depth positive]
      · rw [ite_eq_right positiveChildren,ite_eq_right positiveChildren]
    · rw [dite_eq_right valid,dite_eq_right valid]
  · rw [ite_eq_right validState,ite_eq_right validState]

/-- BOTH complete independent original mixed-stock/pointed SOURCE inverse
    pairs join the ENTIRE graph census to actual recursive roster evaluation. -/
theorem marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_recursive_roster_W_evaluation
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let mixed := markedTowerOriginalMixedEntrySignatureLabels vertices entry marks depth hist
    let source := markedTowerOriginalFullSignatureALLProfilesSourceLabels
      (optionListing vertices) (some entry) (markedTowerReturnedPointedCellMarks entry marks) none depth hist
    (∀ original,mixed.backward (mixed.forward original)=original) ∧
    (∀ numeric,mixed.forward (mixed.backward numeric)=numeric) ∧
    (∀ graph,source.backward (source.forward graph)=graph) ∧
    (∀ code,source.forward (source.backward code)=code) ∧
    finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩=
      markedTowerNativeRosterRecursiveWStep vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist := by
  rw [marked_tower_native_ENTIRE_actual_roster_recursive_W_step _ _ _ (depth+1) (by omega)]
  exact marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_dictionary_W_evaluation
    vertices entry marks depth hist

/-- Every actually traversed child option fits BOTH physical pools. Hence the
    source's subtractions are natural subtraction on every recursive branch. -/
theorem marked_tower_native_ENTIRE_child_options_physical_pool_guards
    (row : MarkedTowerNumericChildRow) (free proper depth : Nat) (input : Nat×Bool)
    (entry : (Fin depth → Nat)×Int)
    (member : entry∈markedTowerNativeChildOptions row free proper depth input) :
    row.1-row.2.1≤free ∧ row.2.1≤proper := by
  have nonzero : Binomial free (row.1-row.2.1)*Binomial proper row.2.1*
      (if row.2.2 then row.2.1 else 1)≠0 := by
    intro zero
    unfold markedTowerNativeChildOptions at member
    rw [ite_eq_left zero] at member
    cases member
  constructor
  · apply Classical.byContradiction
    intro above
    have large : free<row.1-row.2.1 := by omega
    exact nonzero (by rw [binomial_above free _ large,Nat.zero_mul,Nat.zero_mul])
  · apply Classical.byContradiction
    intro above
    have large : proper<row.2.1 := by omega
    exact nonzero (by rw [binomial_above proper _ large,Nat.mul_zero,Nat.zero_mul])

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical

public theorem fr496_sum_nonnegative {A : Type} (xs : List A) (f : A → Int)
    (positive : ∀ a∈xs,0≤f a) : 0≤(xs.map f).sum := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Int.add_nonneg (positive a (List.mem_cons_self ..))
      (ih (fun b member => positive b (List.mem_cons_of_mem a member)))

public theorem fr496_sum_toNat {A : Type} (xs : List A) (f : A → Int)
    (positive : ∀ a∈xs,0≤f a) :
    ((xs.map f).sum).toNat=(xs.map (fun a => (f a).toNat)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail := fun b member => positive b (List.mem_cons_of_mem a member)
    simp only [List.map_cons,List.sum_cons]
    rw [Int.toNat_add (positive a (List.mem_cons_self ..)) (fr496_sum_nonnegative xs f tail),ih tail]

public theorem fr496_remaining_nonnegative {A : Type} (xs : List A) (free proper : Nat)
    (profile : A → MarkedTowerNumericChildRow) (weight : A → Int)
    (positive : ∀ a∈xs,0≤weight a) :
    0≤markedTowerNumericChildRemainingPoolProduct xs free proper profile weight := by
  induction xs generalizing free proper with
  | nil => change (0 : Int)≤1; omega
  | cons a xs ih =>
    unfold markedTowerNumericChildRemainingPoolProduct
    exact Int.mul_nonneg
      (Int.mul_nonneg (Int.natCast_nonneg _) (positive a (List.mem_cons_self ..)))
      (ih _ _ (fun b member => positive b (List.mem_cons_of_mem a member)))

/-- The signed lift formula has a nonnegative complete graph convolution,
    before any conversion to natural numbers or factorial division. -/
theorem marked_tower_numeric_W_ENTIRE_remaining_pool_convolution_nonnegative
    {plain marks : Nat} (table : MarkedTowerNumericWTable)
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) (hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) :
    0≤markedTowerNumericWRemainingPoolChildConvolution table loop free proper depth hist hard inputs := by
  unfold markedTowerNumericWRemainingPoolChildConvolution
  apply fr496_sum_nonnegative
  intro signatures _
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  apply fr496_remaining_nonnegative
  intro i _
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  unfold markedTowerNumericWChildSignatureLift
  dsimp only
  split
  · exact standalone_selfcore_lift_nonnegative _ _ _
  · exact Int.le_refl 0

/-- All keys of one native level group have the same dimensions, independent
    of the physical sizes and entry colors of its ordered child roster. -/
abbrev MarkedTowerNativeWGroupKey (sigma sing j : Nat) :=
  LevelChildDegreeWord (sing+sigma+j+1) j × Fin (sing+sigma+j+1+1)

def markedTowerNativeWGroupKeyListing (sigma sing j : Nat) :
    FiniteListing (MarkedTowerNativeWGroupKey sigma sing j) :=
  levelReturnNativeNamedKeyListing (sing+sigma+j+1) j

/-- Transport a single native group key to each actual accepted physical row.
    Rejected arithmetic rows contribute no independent physical population. -/
noncomputable def markedTowerNativeWAcceptedRowKeyEntries
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat)
    (rows : List MarkedTowerNumericChildRow) (key : MarkedTowerNativeWGroupKey sigma sing j) :
    FiniteWeightedTable (Fin depth → Nat) :=
  if arity : rows.length=j then
    if valid : MarkedTowerReturnedArithmeticLoopCandidateValid
        (size-marks-bitValue (!em)+1) (marks-bitValue em) (sing,sigma,rows) then
      let loop := markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩
      if ∀ row∈rows,0<row.2.1 then
        let target := (markedTowerFullKeyEqualDimensionsLabels
          (sing+sigma+j+1) (markedTowerOrderedNumericParentSize loop) j loop.children.length
          (by change sing+sigma+j+1=sing+sigma+rows.length+1; rw [arity])
          arity.symm).forward key
        weightedTableScale
          ((markedTowerNumericWParentLabelFactor size marks em sigma sing*
            markedTowerOrderedNumericFullKeyNativeCoefficient loop target : Nat) : Int)
          (markedTowerNativeRosterPrefixHardDictionary loop
            (size-marks-(sing+bitValue (!em))) (marks-bitValue em-sigma) depth
            (target.2.val-levelChildDegreeWordShots target.1)
            (markedTowerOrderedNumericFullKeySourceInputs loop target))
      else []
    else []
  else []

/-- The level key is the outer loop. Every complete accepted physical roster
    is accumulated before the group is divided; no key is divided separately. -/
noncomputable def markedTowerNativeWAcceptedKeyFirstTmp
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    FiniteWeightedTable (Fin depth → Nat) :=
  markedTowerHistogramAccumulate
    ((markedTowerNativeWGroupKeyListing sigma sing j).elements.flatMap (fun key =>
      (markedTowerNumericWChildRowIteration j (size-1-sigma-sing) (marks-bitValue em-sigma)).flatMap
        (fun rows => markedTowerNativeWAcceptedRowKeyEntries size marks em sigma sing j depth rows key)))

public theorem fr496_flatmap_observation {A K : Type} (xs : List A)
    (tables : A → FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (xs.flatMap tables) observe=
      (xs.map (fun a => weightedTableObservation (tables a) observe)).sum := by
  unfold weightedTableObservation
  rw [flat_map_weight_sum_integer]

public theorem fr496_roster_lookup {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (free proper depth hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) (hist : Fin depth → Nat) :
    weightedTableLookup (markedTowerNativeRosterPrefixHardDictionary loop free proper depth hard inputs) hist=
      standaloneCfgDictionaryRead (markedTowerNativeRosterPrefixHardDictionary loop free proper depth hard inputs) hist := by
  symm
  apply standalone_cfg_dictionary_read_whole_lookup
  exact marked_tower_ENTIRE_literal_histogram_accumulation_unique _

public theorem fr496_row_key_nonnegative
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) (positive : 0<depth)
    (rows : List MarkedTowerNumericChildRow) (key : MarkedTowerNativeWGroupKey sigma sing j)
    (hist : Fin depth → Nat) :
    0≤weightedTableLookup (markedTowerNativeWAcceptedRowKeyEntries size marks em sigma sing j depth rows key) hist := by
  by_cases arity : rows.length=j
  · subst j
    unfold markedTowerNativeWAcceptedRowKeyEntries
    rw [dite_eq_left rfl]
    by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid
        (size-marks-bitValue (!em)+1) (marks-bitValue em) (sing,sigma,rows)
    · rw [dite_eq_left valid]
      dsimp only
      split
      · rw [weighted_table_scale_lookup,fr496_roster_lookup,
          marked_tower_native_ENTIRE_actual_roster_recursion_original_convolution _ _ _ depth positive]
        exact Int.mul_nonneg (Int.natCast_nonneg _)
          (marked_tower_numeric_W_ENTIRE_remaining_pool_convolution_nonnegative _ _ _ _ _ _ _ _)
      · exact Int.le_refl 0
    · rw [dite_eq_right valid]; exact Int.le_refl 0
  · rw [markedTowerNativeWAcceptedRowKeyEntries,dite_eq_right arity]; exact Int.le_refl 0

public theorem fr496_nat_scale_toNat (n : Nat) (z : Int) :
    ((n : Int)*z).toNat=n*z.toNat := by
  cases z with
  | ofNat k =>
    change ((n : Int)*(k : Int)).toNat=n*k
    rw [←Int.natCast_mul,Int.toNat_natCast]
  | negSucc k =>
    change ((n : Int)*(-(k+1 : Nat) : Int)).toNat=n*0
    rw [Int.mul_neg,←Int.natCast_mul,Int.toNat_neg_natCast,Nat.mul_zero]

public theorem fr496_row_ALL_keys
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) (positive : 0<depth)
    (rows : List MarkedTowerNumericChildRow) (arity : rows.length=j)
    (hist : Fin depth → Nat) :
    ((markedTowerNativeWGroupKeyListing sigma sing j).elements.map (fun key =>
      (weightedTableLookup (markedTowerNativeWAcceptedRowKeyEntries size marks em sigma sing j depth rows key) hist).toNat)).sum=
      markedTowerNumericWDictionaryRawFULLSignatureTerm size marks em (sing,sigma,rows) depth hist := by
  subst j
  unfold markedTowerNativeWGroupKeyListing markedTowerNumericWDictionaryRawFULLSignatureTerm
  by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid
      (size-marks-bitValue (!em)+1) (marks-bitValue em) (sing,sigma,rows)
  · rw [dite_eq_left valid]
    unfold markedTowerNumericWDictionaryFULLSignatureTerm
    change _ = if ∀ row∈rows,0<row.2.1 then
      markedTowerNumericWParentLabelFactor size marks em sigma sing*
        markedTowerNumericWDictionaryFULLKeyCoefficient
          (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩)
          (size-marks-(sing+bitValue (!em))) (marks-bitValue em-sigma) depth hist else 0
    by_cases marked : ∀ row∈rows,0<row.2.1
    · rw [ite_eq_left marked]
      unfold markedTowerNumericWDictionaryFULLKeyCoefficient
      rw [←sum_map_mul_left_nat]
      apply congrArg List.sum
      apply List.map_congr_left
      intro key _
      unfold markedTowerNativeWAcceptedRowKeyEntries
      rw [dite_eq_left rfl,dite_eq_left valid,ite_eq_left marked]
      dsimp only
      rw [weighted_table_scale_lookup,fr496_roster_lookup,Int.natCast_mul,Int.mul_assoc]
      change ((markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)*
        ((markedTowerOrderedNumericFullKeyNativeCoefficient
          (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩) key : Int)*
          standaloneCfgDictionaryRead (markedTowerNativeRosterPrefixHardDictionary
            (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩)
            (size-marks-(sing+bitValue (!em))) (marks-bitValue em-sigma) depth
            (key.2.val-levelChildDegreeWordShots key.1)
            (markedTowerOrderedNumericFullKeySourceInputs
              (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩) key)) hist)).toNat=_
      rw [fr496_nat_scale_toNat]
      apply congrArg (fun n => markedTowerNumericWParentLabelFactor size marks em sigma sing*n)
      apply congrArg Int.toNat
      apply congrArg (fun z => (markedTowerOrderedNumericFullKeyNativeCoefficient
        (markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩) key : Int)*z)
      rw [marked_tower_native_ENTIRE_actual_roster_recursion_original_convolution _ _ _ depth positive,
        marked_tower_numeric_W_ENTIRE_prefix_hard_dictionary_complete_convolution _ _ _ depth positive]
      rfl
    · rw [ite_eq_right marked]
      have zero : ∀ key : MarkedTowerNativeWGroupKey sigma sing rows.length,
          weightedTableLookup (markedTowerNativeWAcceptedRowKeyEntries size marks em sigma sing rows.length depth rows key) hist=0 := by
        intro key
        rw [markedTowerNativeWAcceptedRowKeyEntries,dite_eq_left rfl,dite_eq_left valid,ite_eq_right marked]
        rfl
      simp only [zero,Int.toNat_zero,sum_map_zero_weights]
  · rw [dite_eq_right valid]
    have zero : ∀ key : MarkedTowerNativeWGroupKey sigma sing rows.length,
        weightedTableLookup (markedTowerNativeWAcceptedRowKeyEntries size marks em sigma sing rows.length depth rows key) hist=0 := by
      intro key
      rw [markedTowerNativeWAcceptedRowKeyEntries,dite_eq_left rfl,dite_eq_right valid]
      rfl
    simp only [zero,Int.toNat_zero,sum_map_zero_weights]

/-- Each key-first temporary read is the ENTIRE accepted ALL-key/ALL-row
    numerator. Nonnegativity justifies moving toNat across both finite loops. -/
theorem marked_tower_native_ENTIRE_accepted_key_first_tmp_numerator
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) (positive : 0<depth)
    (hist : Fin depth → Nat) :
    (standaloneCfgDictionaryRead (markedTowerNativeWAcceptedKeyFirstTmp size marks em sigma sing j depth) hist).toNat=
      markedTowerNumericWDictionaryDynamicNumerator size marks em sigma j sing depth hist := by
  rw [markedTowerNativeWAcceptedKeyFirstTmp,marked_tower_ENTIRE_literal_histogram_accumulation_read]
  unfold weightedTableLookup
  rw [fr496_flatmap_observation]
  have each : ∀ key : MarkedTowerNativeWGroupKey sigma sing j,
      weightedTableObservation
        ((markedTowerNumericWChildRowIteration j (size-1-sigma-sing) (marks-bitValue em-sigma)).flatMap
          (fun rows => markedTowerNativeWAcceptedRowKeyEntries size marks em sigma sing j depth rows key))
        (fun h => if h=hist then (1 : Int) else 0)=
      ((markedTowerNumericWChildRowIteration j (size-1-sigma-sing) (marks-bitValue em-sigma)).map
        (fun rows => weightedTableLookup
          (markedTowerNativeWAcceptedRowKeyEntries size marks em sigma sing j depth rows key) hist)).sum := by
    intro key
    exact fr496_flatmap_observation _ _ _
  simp only [each]
  rw [sum_map_exchange_integer,fr496_sum_toNat]
  · unfold markedTowerNumericWDictionaryDynamicNumerator
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows member
    rw [fr496_sum_toNat _ _ (fun key _ => fr496_row_key_nonnegative size marks em sigma sing j depth positive rows key hist)]
    exact fr496_row_ALL_keys size marks em sigma sing j depth positive rows
      ((marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership _ _ _ rows).mp member).1 hist
  · intro rows _
    exact fr496_sum_nonnegative _ _ (fun key _ => fr496_row_key_nonnegative size marks em sigma sing j depth positive rows key hist)

theorem marked_tower_native_ENTIRE_accepted_key_first_tmp_nonnegative
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) (positive : 0<depth)
    (hist : Fin depth → Nat) :
    0≤standaloneCfgDictionaryRead (markedTowerNativeWAcceptedKeyFirstTmp size marks em sigma sing j depth) hist := by
  rw [markedTowerNativeWAcceptedKeyFirstTmp,marked_tower_ENTIRE_literal_histogram_accumulation_read]
  unfold weightedTableLookup
  rw [fr496_flatmap_observation]
  apply fr496_sum_nonnegative
  intro key _
  rw [fr496_flatmap_observation]
  exact fr496_sum_nonnegative _ _ (fun rows _ => fr496_row_key_nonnegative size marks em sigma sing j depth positive rows key hist)

/-- Division is applied once to the complete temporary dictionary coefficient;
    its signed integer value, as well as its natural read, is a J! multiple. -/
theorem marked_tower_native_ENTIRE_accepted_key_first_tmp_exact_division
    (size marks : Nat) (em : Bool)
    (valid : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (hist : Fin (depth+1) → Nat)
    (sigmaBound : sigma<marks-bitValue em+1) (arityBound : j<marks-bitValue em+1) :
    ∃ q : Nat,
      standaloneCfgDictionaryRead (markedTowerNativeWAcceptedKeyFirstTmp size marks em sigma sing j (depth+1)) hist=
        (q*Factorial j : Nat) ∧
      (standaloneCfgDictionaryRead (markedTowerNativeWAcceptedKeyFirstTmp size marks em sigma sing j (depth+1)) hist).toNat /
          Factorial j=q := by
  obtain ⟨q,counted⟩ := marked_tower_numeric_W_ENTIRE_dictionary_group_exact_factorial_divisibility
    size marks em valid sigma j sing depth hist sigmaBound arityBound
  have same := marked_tower_native_ENTIRE_accepted_key_first_tmp_numerator size marks em sigma sing j (depth+1) (by omega) hist
  have nonnegative := marked_tower_native_ENTIRE_accepted_key_first_tmp_nonnegative size marks em sigma sing j (depth+1) (by omega) hist
  refine ⟨q,?_,?_⟩
  · have casted := congrArg (fun n : Nat => (n : Int)) (same.trans counted)
    rw [Int.toNat_of_nonneg nonnegative] at casted
    exact casted
  · rw [same,counted,Nat.mul_div_cancel]
    exact factorial_positive j

/-- Unguarded fixed-row version of the literal child-prefix/hard dictionary. -/
noncomputable def markedTowerNativeWRawRowPrefixHardDictionary
    (depth : Nat) (rows : List MarkedTowerNumericChildRow) (inputs : List (Nat×Bool))
    (free proper hard : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  markedTowerHistogramAccumulate (weightedTableBind
    (markedTowerHistogramAccumulate (markedTowerNativeFixedRowChildEntries depth rows inputs free proper))
    (fun inherited => markedTowerHistogramShift depth inherited (markedTowerNativeHardHistogramDictionary hard depth)))

noncomputable def markedTowerNativeWRawRowKeyEntries
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat)
    (rows : List MarkedTowerNumericChildRow) (key : MarkedTowerNativeWGroupKey sigma sing j) :
    FiniteWeightedTable (Fin depth → Nat) :=
  weightedTableScale
    ((markedTowerNumericWParentLabelFactor size marks em sigma sing*
      levelRefinedNativeNamedChildCoefficient (sing+sigma+j+1) sigma j true key.1 key.2.val : Nat) : Int)
    (markedTowerNativeWRawRowPrefixHardDictionary depth rows
      ((finListing j).elements.map (fun i => ((key.1 i).1.val-bitValue (key.1 i).2,(key.1 i).2)))
      (size-marks-(sing+bitValue (!em))) (marks-bitValue em-sigma)
      (key.2.val-levelChildDegreeWordShots key.1))

public theorem fr496_row_split (rows : List MarkedTowerNumericChildRow)
    (bounded : ∀ row∈rows,row.2.1≤row.1) :
    (rows.map (fun row => row.1-row.2.1)).sum+(rows.map (fun row => row.2.1)).sum=
      (rows.map (fun row => row.1)).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have first := bounded row (List.mem_cons_self ..)
    have tail := ih (fun r member => bounded r (List.mem_cons_of_mem row member))
    simp only [List.map_cons,List.sum_cons]
    omega

public theorem fr496_parent_nonzero_pools (size marks : Nat) (em : Bool) (sigma sing : Nat)
    (nonzero : markedTowerNumericWParentLabelFactor size marks em sigma sing≠0) :
    sing+bitValue (!em)≤size-marks ∧ sigma≤marks-bitValue em := by
  constructor
  · apply Classical.byContradiction
    intro above
    apply nonzero
    unfold markedTowerNumericWParentLabelFactor
    rw [binomial_above _ _ (by omega),Nat.zero_mul,Nat.zero_mul]
  · apply Classical.byContradiction
    intro above
    apply nonzero
    unfold markedTowerNumericWParentLabelFactor
    rw [binomial_above (marks-bitValue em) sigma (by omega),Nat.mul_zero,Nat.zero_mul]

/-- Every dynamic row whose child entry states are genuine derives the exact
    independent physical allocation equations from the two remaining pools. -/
theorem marked_tower_native_ENTIRE_dynamic_row_derived_physical_acceptance
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j : Nat) (rows : List MarkedTowerNumericChildRow)
    (member : rows∈markedTowerNumericWChildRowIteration j (size-1-sigma-sing) (marks-bitValue em-sigma))
    (nonzero : markedTowerNumericWParentLabelFactor size marks em sigma sing≠0)
    (states : ∀ row∈rows,bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1) :
    MarkedTowerNumericWAcceptedOrderedRows size marks em sigma sing rows := by
  obtain ⟨arity,sizes,marked,guards⟩ :=
    (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership _ _ _ rows).mp member
  obtain ⟨ownfree,ownmarks⟩ := fr496_parent_nonzero_pools size marks em sigma sing nonzero
  have split := fr496_row_split rows (fun row member => (guards row member).2.2)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · change sing+1+(rows.map (fun row => row.1-row.2.1)).sum=size-marks-bitValue (!em)+1
    cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at validState ownfree ownmarks marked ⊢ <;> omega
  · change sigma+(rows.map (fun row => row.2.1)).sum=marks-bitValue em
    omega
  · intro row member
    exact ⟨(guards row member).1,(states row member).1,(states row member).2⟩
  · intro row member
    exact (guards row member).2.1

public theorem fr496_options_invalid (row : MarkedTowerNumericChildRow) (free proper depth : Nat)
    (input : Nat×Bool)
    (invalid : ¬(bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1)) :
    markedTowerNativeChildOptions row free proper depth input=[] := by
  unfold markedTowerNativeChildOptions
  rw [marked_tower_numeric_W_ENTIRE_sparse_invalid_state_empty _ _ _ _ invalid]
  dsimp only
  simp only [List.flatMap_nil,ite_self]

public theorem fr496_fixed_row_invalid (depth : Nat) (rows : List MarkedTowerNumericChildRow)
    (inputs : List (Nat×Bool)) (free proper : Nat)
    (invalid : ∃ row∈rows,¬(bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1)) :
    markedTowerNativeFixedRowChildEntries depth rows inputs free proper=[] := by
  induction rows generalizing inputs free proper with
  | nil => obtain ⟨row,member,_⟩ := invalid; cases member
  | cons first rows ih =>
    obtain ⟨row,member,bad⟩ := invalid
    rcases List.mem_cons.mp member with same | tail
    · subst row
      rw [markedTowerNativeFixedRowChildEntries,fr496_options_invalid _ _ _ _ _ bad]
      rfl
    · unfold markedTowerNativeFixedRowChildEntries
      have branches : (fun inherited => markedTowerHistogramShift depth inherited
          (markedTowerNativeFixedRowChildEntries depth rows inputs.tail
            (free-(first.1-first.2.1)) (proper-first.2.1)))=(fun _ => []) := by
        funext inherited
        rw [ih _ _ _ ⟨row,tail,bad⟩]
        rfl
      rw [branches]
      unfold weightedTableBind weightedTableScale
      simp

public theorem fr496_raw_row_invalid (depth : Nat) (rows : List MarkedTowerNumericChildRow)
    (inputs : List (Nat×Bool)) (free proper hard : Nat)
    (invalid : ∃ row∈rows,¬(bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1)) :
    markedTowerNativeWRawRowPrefixHardDictionary depth rows inputs free proper hard=[] := by
  rw [markedTowerNativeWRawRowPrefixHardDictionary,fr496_fixed_row_invalid _ _ _ _ _ invalid]
  rfl

/-- The independent acceptance filters may be removed on every actual child
    iteration row: invalid child states have empty W tables, and parent-zero
    branches vanish before any key or histogram contribution is accumulated. -/
theorem marked_tower_native_ENTIRE_raw_row_key_matches_accepted_physical_stock
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (rows : List MarkedTowerNumericChildRow)
    (member : rows∈markedTowerNumericWChildRowIteration j (size-1-sigma-sing) (marks-bitValue em-sigma))
    (key : MarkedTowerNativeWGroupKey sigma sing j) (hist : Fin depth → Nat) :
    weightedTableLookup (markedTowerNativeWRawRowKeyEntries size marks em sigma sing j depth rows key) hist=
      weightedTableLookup (markedTowerNativeWAcceptedRowKeyEntries size marks em sigma sing j depth rows key) hist := by
  have arity := ((marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership _ _ _ rows).mp member).1
  subst j
  by_cases zero : markedTowerNumericWParentLabelFactor size marks em sigma sing=0
  · unfold markedTowerNativeWRawRowKeyEntries
    rw [zero,Nat.zero_mul,Int.natCast_zero,weighted_table_scale_lookup,Int.zero_mul]
    symm
    unfold markedTowerNativeWAcceptedRowKeyEntries
    rw [dite_eq_left rfl]
    split
    · dsimp only
      split
      · rw [zero,Nat.zero_mul,Int.natCast_zero,weighted_table_scale_lookup,Int.zero_mul]
      · rfl
    · rfl
  · by_cases states : ∀ row∈rows,bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1
    · have accepted := marked_tower_native_ENTIRE_dynamic_row_derived_physical_acceptance
        size marks em validState sigma sing rows.length rows member zero states
      unfold markedTowerNativeWAcceptedRowKeyEntries
      rw [dite_eq_left rfl,dite_eq_left accepted.1,ite_eq_left accepted.2]
      rfl
    · have bad : ∃ row∈rows,¬(bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1) := by
        apply Classical.byContradiction
        intro no
        apply states
        intro row member
        apply Classical.byContradiction
        intro bad
        exact no ⟨row,member,bad⟩
      have invalid : ¬MarkedTowerReturnedArithmeticLoopCandidateValid
          (size-marks-bitValue (!em)+1) (marks-bitValue em) (sing,sigma,rows) := by
        intro accepted
        obtain ⟨row,member,bad⟩ := bad
        exact bad ⟨(accepted.2.2 row member).2.1,(accepted.2.2 row member).2.2⟩
      rw [markedTowerNativeWAcceptedRowKeyEntries,dite_eq_left rfl,dite_eq_right invalid]
      rw [markedTowerNativeWRawRowKeyEntries,fr496_raw_row_invalid _ _ _ _ _ _ bad]
      rfl

public theorem fr496_histogram_product_expansion (depth : Nat)
    (first second : FiniteWeightedTable (Fin depth → Nat)) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (weightedTableBind first (fun h => markedTowerHistogramShift depth h second)) observe=
      (first.map (fun a => (second.map (fun b => a.2*b.2*observe (fun j => a.1 j+b.1 j))).sum)).sum := by
  rw [weighted_table_bind_observation]
  change (first.map (fun a => a.2*weightedTableObservation
    (markedTowerHistogramShift depth a.1 second) observe)).sum=_
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [markedTowerHistogramShift,weighted_table_pushforward_observation]
  unfold weightedTableObservation
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  exact (Int.mul_assoc _ _ _).symm

public theorem fr496_histogram_product_commute (depth : Nat)
    (first second : FiniteWeightedTable (Fin depth → Nat)) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (weightedTableBind first (fun h => markedTowerHistogramShift depth h second)) observe=
      weightedTableObservation (weightedTableBind second (fun h => markedTowerHistogramShift depth h first)) observe := by
  rw [fr496_histogram_product_expansion,fr496_histogram_product_expansion,sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have added : (fun j => a.1 j+b.1 j)=(fun j => b.1 j+a.1 j) := by
    funext j
    exact Nat.add_comm _ _
  rw [added,Int.mul_comm a.2 b.2]

public theorem fr496_children_dictionary_observation (depth : Nat) (inputs : List (Nat×Bool))
    (size proper free : Nat) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeChildrenDictionary depth inputs size proper free) observe=
      ((markedTowerNumericWChildRowIteration inputs.length size proper).map (fun rows =>
        weightedTableObservation (markedTowerNativeFixedRowChildEntries depth rows inputs free proper) observe)).sum := by
  rw [markedTowerNativeChildrenDictionary,marked_tower_ENTIRE_literal_histogram_accumulation_observation,
    marked_tower_native_ENTIRE_children_rec_accumulators]
  simp only [Nat.zero_add,Int.one_mul]
  exact marked_tower_native_ENTIRE_dynamic_child_row_interleaving depth inputs size proper free observe

public theorem fr496_raw_row_hard_observation (depth : Nat) (rows : List MarkedTowerNumericChildRow)
    (inputs : List (Nat×Bool)) (free proper hard : Nat) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeWRawRowPrefixHardDictionary depth rows inputs free proper hard) observe=
      weightedTableObservation (markedTowerNativeFixedRowChildEntries depth rows inputs free proper)
        (fun inherited => weightedTableObservation
          (markedTowerHistogramShift depth inherited (markedTowerNativeHardHistogramEntries hard depth)) observe) := by
  rw [markedTowerNativeWRawRowPrefixHardDictionary,marked_tower_ENTIRE_literal_histogram_accumulation_observation,
    weighted_table_bind_observation,marked_tower_ENTIRE_literal_histogram_accumulation_observation]
  apply weighted_table_observation_congr
  intro inherited
  rw [markedTowerHistogramShift,markedTowerHistogramShift,weighted_table_pushforward_observation,
    weighted_table_pushforward_observation,markedTowerNativeHardHistogramDictionary,
    marked_tower_ENTIRE_literal_histogram_accumulation_observation]

/-- Literal key-first, hard-histogram-first temporary construction over the
    complete native FULL-key level table and actual _tt_children dictionary. -/
noncomputable def markedTowerNativeWFullKeyTmp
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  markedTowerHistogramAccumulate
    ((markedTowerNativeWGroupKeyListing sigma sing j).elements.flatMap (fun key =>
      weightedTableScale
        ((markedTowerNumericWParentLabelFactor size marks em sigma sing*
          levelRefinedNativeNamedChildCoefficient (sing+sigma+j+1) sigma j true key.1 key.2.val : Nat) : Int)
        (weightedTableBind (markedTowerNativeHardHistogramEntries
          (key.2.val-levelChildDegreeWordShots key.1) depth) (fun h =>
            markedTowerHistogramShift depth h (markedTowerNativeChildrenDictionary depth
              ((finListing j).elements.map (fun i => ((key.1 i).1.val-bitValue (key.1 i).2,(key.1 i).2)))
              (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))))))))

public theorem fr496_full_tmp_raw_rows
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeWFullKeyTmp size marks em sigma sing j depth) hist=
      ((markedTowerNativeWGroupKeyListing sigma sing j).elements.map (fun key =>
        ((markedTowerNumericWChildRowIteration j (size-1-sigma-sing) (marks-bitValue em-sigma)).map (fun rows =>
          weightedTableLookup (markedTowerNativeWRawRowKeyEntries size marks em sigma sing j depth rows key) hist)).sum)).sum := by
  rw [markedTowerNativeWFullKeyTmp,marked_tower_ENTIRE_literal_histogram_accumulation_read]
  unfold weightedTableLookup
  rw [fr496_flatmap_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [weighted_table_scale_observation,fr496_histogram_product_commute,weighted_table_bind_observation,
    fr496_children_dictionary_observation]
  simp only [List.length_map,fin_listing_length]
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  rw [markedTowerNativeWRawRowKeyEntries,weighted_table_scale_observation]
  apply congrArg (fun value => _*value)
  symm
  exact fr496_raw_row_hard_observation _ _ _ _ _ _ _

/-- The unguarded native child recursion and literal key/hard/child loop
    schedule produce exactly the accepted independent physical temporary. -/
theorem marked_tower_native_ENTIRE_FULL_key_first_tmp_physical_stock
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeWFullKeyTmp size marks em sigma sing j depth) hist=
      standaloneCfgDictionaryRead (markedTowerNativeWAcceptedKeyFirstTmp size marks em sigma sing j depth) hist := by
  rw [fr496_full_tmp_raw_rows,markedTowerNativeWAcceptedKeyFirstTmp,
    marked_tower_ENTIRE_literal_histogram_accumulation_read]
  unfold weightedTableLookup
  rw [fr496_flatmap_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [fr496_flatmap_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows member
  exact marked_tower_native_ENTIRE_raw_row_key_matches_accepted_physical_stock
    size marks em validState sigma sing j depth rows member key hist

/-- All original rows and keys, actual child recursion, and hard-first loop
    order join the complete graph numerator before any J! division. -/
theorem marked_tower_native_ENTIRE_FULL_key_first_tmp_numerator
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) :
    (standaloneCfgDictionaryRead (markedTowerNativeWFullKeyTmp size marks em sigma sing j depth) hist).toNat=
      markedTowerNumericWDictionaryDynamicNumerator size marks em sigma j sing depth hist := by
  rw [marked_tower_native_ENTIRE_FULL_key_first_tmp_physical_stock size marks em validState]
  exact marked_tower_native_ENTIRE_accepted_key_first_tmp_numerator size marks em sigma sing j depth positive hist

theorem marked_tower_native_ENTIRE_FULL_key_first_tmp_exact_division
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (hist : Fin (depth+1) → Nat)
    (sigmaBound : sigma<marks-bitValue em+1) (arityBound : j<marks-bitValue em+1) :
    ∃ q : Nat,
      standaloneCfgDictionaryRead (markedTowerNativeWFullKeyTmp size marks em sigma sing j (depth+1)) hist=
        (q*Factorial j : Nat) ∧
      (standaloneCfgDictionaryRead (markedTowerNativeWFullKeyTmp size marks em sigma sing j (depth+1)) hist).toNat / Factorial j=q := by
  rw [marked_tower_native_ENTIRE_FULL_key_first_tmp_physical_stock size marks em validState]
  exact marked_tower_native_ENTIRE_accepted_key_first_tmp_exact_division
    size marks em validState sigma sing j depth hist sigmaBound arityBound

public theorem fr496_map_values_read {K : Type} (table : FiniteWeightedTable K)
    (f : Int → Int) (zero : f 0=0) (key : K) :
    standaloneCfgDictionaryRead (table.map (fun entry => (entry.1,f entry.2))) key=
      f (standaloneCfgDictionaryRead table key) := by
  induction table with
  | nil => exact zero.symm
  | cons entry rest ih =>
    simp only [List.map_cons,standaloneCfgDictionaryRead]
    by_cases same : entry.1=key
    · rw [ite_eq_left same,ite_eq_left same]
    · rw [ite_eq_right same,ite_eq_right same,ih]

public theorem fr496_map_values_unique {K : Type} (table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) (f : Int → Int) :
    ((table.map (fun entry => (entry.1,f entry.2))).map Prod.fst).Nodup := by
  simpa only [List.map_map,Function.comp_def] using unique

/-- Literal per-group division is performed on the coalesced temporary values. -/
noncomputable def markedTowerNativeWFullKeyDividedGroup
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  (markedTowerNativeWFullKeyTmp size marks em sigma sing j depth).map
    (fun entry => (entry.1,entry.2/(Factorial j : Int)))

theorem marked_tower_native_ENTIRE_FULL_key_divided_group_read
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) :
    weightedTableLookup (markedTowerNativeWFullKeyDividedGroup size marks em sigma sing j depth) hist=
      (markedTowerNumericWDictionaryDynamicNumerator size marks em sigma j sing depth hist / Factorial j : Nat) := by
  have unique : ((markedTowerNativeWFullKeyTmp size marks em sigma sing j depth).map Prod.fst).Nodup :=
    marked_tower_ENTIRE_literal_histogram_accumulation_unique _
  rw [markedTowerNativeWFullKeyDividedGroup,←standalone_cfg_dictionary_read_whole_lookup _
    (fr496_map_values_unique _ unique (fun z => z/(Factorial j : Int))) hist,
    fr496_map_values_read _ (fun z => z/(Factorial j : Int)) (Int.zero_ediv _) hist]
  have nonnegative := marked_tower_native_ENTIRE_accepted_key_first_tmp_nonnegative size marks em sigma sing j depth positive hist
  rw [←marked_tower_native_ENTIRE_FULL_key_first_tmp_physical_stock size marks em validState] at nonnegative
  have casted := Int.toNat_of_nonneg nonnegative
  rw [←casted,marked_tower_native_ENTIRE_FULL_key_first_tmp_numerator size marks em validState sigma sing j depth positive,
    ←Int.natCast_ediv]

/-- Complete group traversal and literal additive out dictionary, with each
    J! division after all native FULL keys and all hard/child rows. -/
noncomputable def markedTowerNativeWFullKeyOut
    (size marks : Nat) (em : Bool) (depth : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
    markedTowerHistogramAccumulate
      ((List.range (marks-bitValue em+1)).flatMap (fun sigma =>
        (List.range (marks-bitValue em+1)).flatMap (fun j =>
          (List.range size).flatMap (fun sing =>
            markedTowerNativeWFullKeyDividedGroup size marks em sigma sing j depth))))
  else []

/-- Every output query, including absent signatures and invalid states, equals
    the complete physical-size W evaluator. This is an unpruned FULL-key port;
    native reduced-key conversion, cache recursion and root assembly are separate. -/
theorem marked_tower_native_ENTIRE_FULL_key_out_physical_size_evaluator
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeWFullKeyOut size marks em depth) hist=
      (markedTowerNumericWSizeEvaluator size marks em depth hist : Int) := by
  rw [marked_tower_numeric_W_ENTIRE_physical_size_evaluator_dynamic_equation]
  rw [←marked_tower_numeric_W_ENTIRE_dictionary_dynamic_step size marks em depth positive]
  unfold markedTowerNativeWFullKeyOut markedTowerNumericWDictionaryDynamicStep
  by_cases validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size
  · rw [ite_eq_left validState,ite_eq_left validState,marked_tower_ENTIRE_literal_histogram_accumulation_read]
    unfold weightedTableLookup
    rw [fr496_flatmap_observation]
    have group : ∀ sigma,
        weightedTableObservation
          ((List.range (marks-bitValue em+1)).flatMap (fun j =>
            (List.range size).flatMap (fun sing => markedTowerNativeWFullKeyDividedGroup size marks em sigma sing j depth)))
          (fun h => if h=hist then (1 : Int) else 0)=
        (((List.range (marks-bitValue em+1)).map (fun j => ((List.range size).map (fun sing =>
          markedTowerNumericWDictionaryDynamicNumerator size marks em sigma j sing depth hist / Factorial j)).sum)).sum : Int) := by
      intro sigma
      rw [fr496_flatmap_observation]
      have arities : ∀ j,
          weightedTableObservation ((List.range size).flatMap (fun sing => markedTowerNativeWFullKeyDividedGroup size marks em sigma sing j depth))
            (fun h => if h=hist then (1 : Int) else 0)=
          (((List.range size).map (fun sing => markedTowerNumericWDictionaryDynamicNumerator size marks em sigma j sing depth hist / Factorial j)).sum : Int) := by
        intro j
        rw [fr496_flatmap_observation]
        have each : ∀ sing,weightedTableObservation (markedTowerNativeWFullKeyDividedGroup size marks em sigma sing j depth)
            (fun h => if h=hist then (1 : Int) else 0)=
            (markedTowerNumericWDictionaryDynamicNumerator size marks em sigma j sing depth hist / Factorial j : Nat) := by
          intro sing
          exact marked_tower_native_ENTIRE_FULL_key_divided_group_read size marks em validState sigma sing j depth positive hist
        simp only [each]
        exact sum_map_nat_cast _ _
      simp only [arities]
      exact sum_map_nat_cast _ _
    simp only [group]
    exact sum_map_nat_cast _ _
  · rw [ite_eq_right validState,ite_eq_right validState]
    rfl

/-- BOTH protected independent original mixed-stock and pointed SOURCE pairs
    retain the whole graph count through complete key-first tmp, one J! division
    per group, and literal out.get/add/assignment. -/
theorem marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_FULL_key_out_W_evaluation
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let mixed := markedTowerOriginalMixedEntrySignatureLabels vertices entry marks depth hist
    let source := markedTowerOriginalFullSignatureALLProfilesSourceLabels
      (optionListing vertices) (some entry) (markedTowerReturnedPointedCellMarks entry marks) none depth hist
    (∀ original,mixed.backward (mixed.forward original)=original) ∧
    (∀ numeric,mixed.forward (mixed.backward numeric)=numeric) ∧
    (∀ graph,source.backward (source.forward graph)=graph) ∧
    (∀ code,source.forward (source.backward code)=code) ∧
    (finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩ : Int)=
      standaloneCfgDictionaryRead (markedTowerNativeWFullKeyOut vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1)) hist := by
  rw [marked_tower_native_ENTIRE_FULL_key_out_physical_size_evaluator _ _ _ (depth+1) (by omega)]
  have previous := marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_W_size_evaluation vertices entry marks depth hist
  exact ⟨previous.1,previous.2.1,previous.2.2.1,previous.2.2.2.1,congrArg (fun n : Nat => (n : Int)) previous.2.2.2.2⟩

/-- The actual integer divmod assertion succeeds on every complete native
    group, for every queried signature. Individual key terms are never divided. -/
theorem marked_tower_native_ENTIRE_FULL_key_tmp_divmod_no_remainder
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (hist : Fin (depth+1) → Nat)
    (sigmaBound : sigma<marks-bitValue em+1) (arityBound : j<marks-bitValue em+1) :
    let v := standaloneCfgDictionaryRead (markedTowerNativeWFullKeyTmp size marks em sigma sing j (depth+1)) hist
    v % (Factorial j : Int)=0 ∧
      v / (Factorial j : Int)=
        (markedTowerNumericWDictionaryDynamicNumerator size marks em sigma j sing (depth+1) hist / Factorial j : Nat) := by
  obtain ⟨q,counted,divided⟩ := marked_tower_native_ENTIRE_FULL_key_first_tmp_exact_division
    size marks em validState sigma sing j depth hist sigmaBound arityBound
  have numerator := marked_tower_native_ENTIRE_FULL_key_first_tmp_numerator
    size marks em validState sigma sing j (depth+1) (by omega) hist
  have factor : (Factorial j : Int)≠0 := by
    have positive := factorial_positive j
    omega
  dsimp only
  constructor
  · rw [counted,Int.natCast_mul,Int.mul_emod_left]
  · rw [counted,Int.natCast_mul,Int.mul_ediv_cancel _ factor]
    rw [numerator] at divided
    exact (congrArg (fun n : Nat => (n : Int)) divided).symm

/-- The output dictionary has one physical histogram key per entry, also at
    invalid states. Its getter is therefore the literal first-match lookup. -/
theorem marked_tower_native_ENTIRE_FULL_key_out_unique
    (size marks : Nat) (em : Bool) (depth : Nat) :
    ((markedTowerNativeWFullKeyOut size marks em depth).map Prod.fst).Nodup := by
  unfold markedTowerNativeWFullKeyOut
  split
  · exact marked_tower_ENTIRE_literal_histogram_accumulation_unique _
  · exact List.nodup_nil

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u v
public theorem fr497_weighted_tag_card {A : Type u} {K : Type v}
    (population : FiniteListing A) (keys : FiniteListing K) (tag : A → K) (value : K → Int) :
    (population.elements.map (fun a => value (tag a))).sum =
      (keys.elements.map (fun k => (finiteCardinality ⟨subtypeListing population (fun a => tag a=k)⟩ : Int)*value k)).sum := by
  have grouped := weighted_tag_grouping_integer population.elements keys tag (fun _ => 1) value
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  apply congrArg (fun n : Int => n*value key)
  rw [←weighted_subtype_sum_integer population (fun a => tag a=key) (fun _ => 1)]
  have constant := sum_map_constant (subtypeListing population (fun a => tag a=key)).elements 1
  rw [Nat.mul_one] at constant
  have casted := sum_map_nat_cast (subtypeListing population (fun a => tag a=key)).elements (fun _ => 1)
  rw [constant] at casted
  exact casted.trans (congrArg (fun n : Nat => (n : Int))
    (cardinality_from_listing ⟨subtypeListing population (fun a => tag a=key)⟩ (subtypeListing population (fun a => tag a=key))).symm)

/-- Convert the complete FULL native key into the literal hard-return and
    nonreturn-child coordinates used by the tower table. -/
def markedTowerNativeFullToMKey {parentSize children : Nat}
    (full : LevelChildDegreeWord parentSize children × Fin (parentSize+1)) :
    LevelChildDegreeWord parentSize children × Fin (parentSize+1) :=
  (levelChildWordWithoutReturn full.1,
    ⟨full.2.val-levelChildDegreeWordShots full.1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) full.2.isLt⟩)

public theorem fr497_input_weighted_transport {V : Type u} (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {a : V // children a}) :
    ∀ value : (LevelChildDegreeWord (listing.elements.length-1) (selectionSize listing.elements children) ×
        Fin (listing.elements.length-1+1)) → Int,
    ((levelReturnNativeNamedKeyListing (listing.elements.length-1) (selectionSize listing.elements children)).elements.map
      (fun full => (levelRefinedNativeNamedChildCoefficient (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome full.1 full.2.val : Int)*
          value (markedTowerNativeFullToMKey full))).sum =
    ((levelReturnNativeNamedKeyListing (listing.elements.length-1) (selectionSize listing.elements children)).elements.map
      (fun key => (levelNativeNamedReturnCoordinateCoefficient (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome true key.1 key.2.val : Int)*
          value key)).sum := by
  intro value
  let population := levelMarkedFlatGraphListing listing h (fun a => marks a ∨ children a) ret
  let keys := levelReturnNativeNamedKeyListing (listing.elements.length-1) (selectionSize listing.elements children)
  have full := fr497_weighted_tag_card population keys (levelActualNamedChildInputKey listing indexing)
    (fun key => value (markedTowerNativeFullToMKey key))
  have reduced := fr497_weighted_tag_card population keys
    (levelActualNamedReturnCoordinateInputKey listing indexing true) value
  have coeff : ∀ key,
      finiteCardinality ⟨subtypeListing population (fun graph => levelActualNamedChildInputKey listing indexing graph=key)⟩=
        levelRefinedNativeNamedChildCoefficient (listing.elements.length-1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome key.1 key.2.val := by
    intro key
    have predicates : (fun graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) ret =>
        levelActualNamedChildInputKey listing indexing graph=key)=
        LevelNamedChildInputSelection listing indexing ret key.1 key.2.val := by
      funext graph
      exact propext (level_actual_named_child_input_key_selection listing indexing graph key)
    rw [predicates]
    exact level_named_input_native_coefficient_count listing colors indexing key.1 key.2.val
  have coeffM : ∀ key,
      finiteCardinality ⟨subtypeListing population
        (fun graph => levelActualNamedReturnCoordinateInputKey listing indexing true graph=key)⟩=
        levelNativeNamedReturnCoordinateCoefficient (listing.elements.length-1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome true key.1 key.2.val := by
    intro key
    exact level_named_return_coordinate_fiber_native_count listing colors indexing true key
  simp only [coeff] at full
  simp only [coeffM] at reduced
  exact full.symm.trans reduced

/-- Weighted transport over ALL finite keys, including unsupported FULL keys,
    invalid lifts, empty fibers and invalid color budgets. -/
theorem marked_tower_native_ENTIRE_FULL_to_M_weighted_observation
    (parentSize marks children : Nat)
    (value : (LevelChildDegreeWord parentSize children × Fin (parentSize+1)) → Int) :
    ((levelReturnNativeNamedKeyListing parentSize children).elements.map (fun full =>
      (levelRefinedNativeNamedChildCoefficient parentSize marks children true full.1 full.2.val : Int)*
        value (markedTowerNativeFullToMKey full))).sum =
    ((levelReturnNativeNamedKeyListing parentSize children).elements.map (fun key =>
      (levelTowerReturnNativeCoefficient parentSize children marks key.1 key.2.val : Int)*value key)).sum := by
  by_cases guard : marks+children+bitValue true≤parentSize
  · let listing := levelNumericInputListing parentSize marks children true
    let indexing := (finLabelIso (level_numeric_input_child_count parentSize marks children true)).trans
      (levelCanonicalChildVertexLabels parentSize marks children true)
    have counted := fr497_input_weighted_transport listing
      (levelNumericInputColorSpec parentSize marks children true) indexing
    rw [level_numeric_input_parent_size parentSize marks children true guard,level_numeric_input_mark_count,
      level_numeric_input_child_count,level_numeric_input_return_flag] at counted
    exact counted value
  · have fullZero : ∀ full : LevelChildDegreeWord parentSize children × Fin (parentSize+1),
        levelRefinedNativeNamedChildCoefficient parentSize marks children true full.1 full.2.val=0 :=
      fun full => level_refined_native_named_child_invalid _ _ _ _ _ _ guard
    have reducedZero : ∀ key : LevelChildDegreeWord parentSize children × Fin (parentSize+1),
        levelTowerReturnNativeCoefficient parentSize children marks key.1 key.2.val=0 :=
      fun key => level_native_named_return_coordinate_invalid _ _ _ _ _ _ _ guard
    simp only [fullZero,reducedZero,Int.natCast_zero,Int.zero_mul]

/-- Literal production key: hard-return count and the ordered nonreturn
    degree/return-shot roster. Child order is preserved. -/
abbrev MarkedTowerNativeMKey := Nat × List (Nat × Bool)

def markedTowerNativeMKey {parentSize children : Nat}
    (key : LevelChildDegreeWord parentSize children × Fin (parentSize+1)) : MarkedTowerNativeMKey :=
  (key.2.val,(finListing children).elements.map (fun child => ((key.1 child).1.val,(key.1 child).2)))

/-- Sparse reduced M table in literal (q,tg) coordinates. Coefficients are
    the protected all-order native tower M coefficients. -/
def markedTowerNativeMTable (parentSize marks children : Nat) : FiniteWeightedTable MarkedTowerNativeMKey :=
  (levelTowerReturnNativeSparseTable parentSize children marks).map
    (fun entry => (markedTowerNativeMKey entry.1,(entry.2 : Int)))

public theorem fr497_sparse_M_observation (parentSize marks children : Nat)
    (value : (LevelChildDegreeWord parentSize children × Fin (parentSize+1)) → Int) :
    ((levelTowerReturnNativeSparseTable parentSize children marks).map
      (fun entry => (entry.2 : Int)*value entry.1)).sum =
    ((levelReturnNativeNamedKeyListing parentSize children).elements.map (fun key =>
      (levelTowerReturnNativeCoefficient parentSize children marks key.1 key.2.val : Int)*value key)).sum := by
  unfold levelTowerReturnNativeSparseTable levelNativeNamedReturnCoordinateSparseTable
  rw [filtered_weighted_sum_integer]
  have drop : ∀ entry : (LevelChildDegreeWord parentSize children × Fin (parentSize+1)) × Nat,
      (if entry.2≠0 then (entry.2 : Int)*value entry.1 else 0)=(entry.2 : Int)*value entry.1 := by
    intro entry
    by_cases zero : entry.2=0 <;> simp [zero]
  simp only [drop,levelNativeNamedReturnCoordinateTable,List.map_map,Function.comp_def]
  rfl

/-- Omitting zero M entries and using literal q/tg coordinates preserves
    EVERY weighted query, without a support or validity premise. -/
theorem marked_tower_native_ENTIRE_FULL_to_sparse_M_table_observation
    (parentSize marks children : Nat) (value : MarkedTowerNativeMKey → Int) :
    ((levelReturnNativeNamedKeyListing parentSize children).elements.map (fun full =>
      (levelRefinedNativeNamedChildCoefficient parentSize marks children true full.1 full.2.val : Int)*
        value (markedTowerNativeMKey (markedTowerNativeFullToMKey full)))).sum =
      weightedTableObservation (markedTowerNativeMTable parentSize marks children) value := by
  rw [marked_tower_native_ENTIRE_FULL_to_M_weighted_observation parentSize marks children
    (fun key => value (markedTowerNativeMKey key))]
  simpa only [markedTowerNativeMTable,weightedTableObservation,List.map_map,Function.comp_def] using
    (fr497_sparse_M_observation parentSize marks children (fun key => value (markedTowerNativeMKey key))).symm

public theorem fr497_flatmap_observation {A K : Type} (rows : List A)
    (table : A → FiniteWeightedTable K) (value : K → Int) :
    weightedTableObservation (rows.flatMap table) value=
      (rows.map (fun a => weightedTableObservation (table a) value)).sum := by
  induction rows with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.flatMap_cons,weightedTableObservation,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
    rw [ih]

/-- Actual reduced-key tmp schedule: each sparse M item, then every hard
    histogram, then every literal child-dictionary item. -/
noncomputable def markedTowerNativeWMKeyTmp
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  markedTowerHistogramAccumulate
    ((markedTowerNativeMTable (sing+sigma+j+1) sigma j).flatMap (fun entry =>
      weightedTableScale ((markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)*entry.2)
        (weightedTableBind (markedTowerNativeHardHistogramEntries entry.1.1 depth) (fun h =>
          markedTowerHistogramShift depth h (markedTowerNativeChildrenDictionary depth entry.1.2
            (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))))))))

/-- Full and reduced native schedules compute the SAME temporary read at
    every signature, before any J! division. -/
theorem marked_tower_native_ENTIRE_M_key_tmp_FULL_key_tmp
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeWMKeyTmp size marks em sigma sing j depth) hist=
      standaloneCfgDictionaryRead (markedTowerNativeWFullKeyTmp size marks em sigma sing j depth) hist := by
  rw [markedTowerNativeWMKeyTmp,markedTowerNativeWFullKeyTmp,
    marked_tower_ENTIRE_literal_histogram_accumulation_read,marked_tower_ENTIRE_literal_histogram_accumulation_read]
  let value : MarkedTowerNativeMKey → Int := fun key =>
    weightedTableLookup (weightedTableBind (markedTowerNativeHardHistogramEntries key.1 depth) (fun h =>
      markedTowerHistogramShift depth h (markedTowerNativeChildrenDictionary depth key.2
        (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))))) hist
  have transport := marked_tower_native_ENTIRE_FULL_to_sparse_M_table_observation
    (sing+sigma+j+1) sigma j value
  unfold weightedTableLookup
  rw [fr497_flatmap_observation,fr497_flatmap_observation]
  simp only [weighted_table_scale_observation,Int.natCast_mul,Int.mul_assoc]
  rw [sum_map_mul_left_integer,sum_map_mul_left_integer]
  apply congrArg (fun z : Int => (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)*z)
  exact transport.symm

public theorem fr497_zero_sum {A : Type} (rows : List A) :
    (rows.map (fun _ => (0 : Int))).sum=0 := by
  induction rows with
  | nil => rfl
  | cons a tail ih => simp only [List.map_cons,List.sum_cons,ih,Int.zero_add]

/-- Consolidated production early guards, in their literal remaining
    physical-size and remaining-mark populations. -/
def MarkedTowerNativeWGroupRejected (size marks : Nat) (em : Bool) (sigma sing j : Nat) : Prop :=
  (j=0 ∧ marks-bitValue em-sigma≠0) ∨
  (0<j ∧ marks-bitValue em-sigma<j) ∨
  size-1-sigma-sing<2*j ∨ (j=0 ∧ size-1-sigma-sing≠0)

public theorem fr497_M_tmp_early_zero
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat)
    (rejected : MarkedTowerNativeWGroupRejected size marks em sigma sing j) :
    standaloneCfgDictionaryRead (markedTowerNativeWMKeyTmp size marks em sigma sing j depth) hist=0 := by
  rw [marked_tower_native_ENTIRE_M_key_tmp_FULL_key_tmp]
  have lower : (j=0 ∧ (size-1-sigma-sing≠0 ∨ marks-bitValue em-sigma≠0)) ∨
      marks-bitValue em-sigma<j ∨ size-1-sigma-sing<2*j := by
    rcases rejected with ⟨zero,missing⟩ | ⟨_,small⟩ | small | ⟨zero,missing⟩
    · exact Or.inl ⟨zero,Or.inr missing⟩
    · exact Or.inr (Or.inl small)
    · exact Or.inr (Or.inr small)
    · exact Or.inl ⟨zero,Or.inl missing⟩
  have numerator := marked_tower_native_ENTIRE_FULL_key_first_tmp_numerator
    size marks em validState sigma sing j depth positive hist
  rw [marked_tower_numeric_W_ENTIRE_dictionary_dynamic_numerator size marks em sigma j sing depth positive,
    marked_tower_numeric_W_ENTIRE_dynamic_FULL_numerator_early_rejection
      markedTowerNumericWSizeEvaluator size marks em sigma j sing depth hist lower] at numerator
  have nonnegative := marked_tower_native_ENTIRE_accepted_key_first_tmp_nonnegative size marks em sigma sing j depth positive hist
  rw [←marked_tower_native_ENTIRE_FULL_key_first_tmp_physical_stock size marks em validState] at nonnegative
  have casted := Int.toNat_of_nonneg nonnegative
  rw [numerator] at casted
  exact casted.symm

/-- One literal M item, with empty child-table and zero-base skips. -/
noncomputable def markedTowerNativeWMItemEntries
    (size marks : Nat) (em : Bool) (sigma sing depth : Nat)
    (entry : MarkedTowerNativeMKey × Int) : FiniteWeightedTable (Fin depth → Nat) :=
  let combs := markedTowerNativeChildrenDictionary depth entry.1.2
    (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
  if combs=[] then [] else
    (markedTowerNativeHardHistogramEntries entry.1.1 depth).flatMap (fun h =>
      let base := (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)*entry.2*h.2
      if base=0 then [] else weightedTableScale base (markedTowerHistogramShift depth h.1 combs))

public theorem fr497_M_item_observation
    (size marks : Nat) (em : Bool) (sigma sing depth : Nat)
    (entry : MarkedTowerNativeMKey × Int) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeWMItemEntries size marks em sigma sing depth entry) observe=
      weightedTableObservation
        (weightedTableScale ((markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)*entry.2)
          (weightedTableBind (markedTowerNativeHardHistogramEntries entry.1.1 depth) (fun h =>
            markedTowerHistogramShift depth h (markedTowerNativeChildrenDictionary depth entry.1.2
              (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))))))) observe := by
  unfold markedTowerNativeWMItemEntries
  dsimp only
  rw [weighted_table_scale_observation,weighted_table_bind_observation]
  by_cases empty : markedTowerNativeChildrenDictionary depth entry.1.2
      (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))=[]
  · rw [ite_eq_left empty]
    simp only [empty,markedTowerHistogramShift,weightedTablePushforward,List.map_nil,
      weightedTableObservation,List.sum_nil,Int.mul_zero]
    rw [fr497_zero_sum,Int.mul_zero]
  · rw [ite_eq_right empty,fr497_flatmap_observation]
    unfold weightedTableObservation
    rw [←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    dsimp only
    by_cases zero : (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)*entry.2*h.2=0
    · rw [ite_eq_left zero]
      simp only [List.map_nil,List.sum_nil]
      rw [←Int.mul_assoc,zero,Int.zero_mul]
    · rw [ite_eq_right zero]
      exact (weighted_table_scale_observation _ _ observe).trans (Int.mul_assoc _ _ _)

/-- Production tmp with its early group guards and actual sparse M item,
    hard-histogram and child dictionary traversals. -/
noncomputable def markedTowerNativeWMProductionTmp
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  if MarkedTowerNativeWGroupRejected size marks em sigma sing j ∨
      markedTowerNumericWParentLabelFactor size marks em sigma sing=0 then [] else
    markedTowerHistogramAccumulate ((markedTowerNativeMTable (sing+sigma+j+1) sigma j).flatMap
      (markedTowerNativeWMItemEntries size marks em sigma sing depth))

/-- Every production skip is justified at every query; no required original
    graph or physical allocation is silently removed. -/
theorem marked_tower_native_ENTIRE_M_production_tmp_FULL_key_tmp
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeWMProductionTmp size marks em sigma sing j depth) hist=
      standaloneCfgDictionaryRead (markedTowerNativeWFullKeyTmp size marks em sigma sing j depth) hist := by
  rw [←marked_tower_native_ENTIRE_M_key_tmp_FULL_key_tmp]
  unfold markedTowerNativeWMProductionTmp
  by_cases skipped : MarkedTowerNativeWGroupRejected size marks em sigma sing j ∨
      markedTowerNumericWParentLabelFactor size marks em sigma sing=0
  · rw [ite_eq_left skipped]
    rcases skipped with rejected | zero
    · exact (fr497_M_tmp_early_zero size marks em validState sigma sing j depth positive hist rejected).symm
    · rw [markedTowerNativeWMKeyTmp,marked_tower_ENTIRE_literal_histogram_accumulation_read]
      unfold weightedTableLookup
      rw [fr497_flatmap_observation]
      simp only [weighted_table_scale_observation,zero,Int.natCast_zero,Int.zero_mul]
      exact (fr497_zero_sum _).symm
  · rw [ite_eq_right skipped,markedTowerNativeWMKeyTmp,
      marked_tower_ENTIRE_literal_histogram_accumulation_read,marked_tower_ENTIRE_literal_histogram_accumulation_read]
    unfold weightedTableLookup
    rw [fr497_flatmap_observation,fr497_flatmap_observation]
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    exact fr497_M_item_observation size marks em sigma sing depth entry _

/-- Literal q/tg keys retain every named child position injectively. -/
theorem marked_tower_native_ENTIRE_M_key_injective {parentSize children : Nat}
    (first second : LevelChildDegreeWord parentSize children × Fin (parentSize+1))
    (same : markedTowerNativeMKey first=markedTowerNativeMKey second) : first=second := by
  apply Prod.ext
  · funext child
    have words := congrArg (fun k : MarkedTowerNativeMKey => k.2) same
    have atChild := List.map_inj_left.mp words child ((finListing children).complete child)
    exact Prod.ext (Fin.ext (congrArg (fun k : Nat×Bool => k.1) atChild))
      (congrArg (fun k : Nat×Bool => k.2) atChild)
  · exact Fin.ext (congrArg (fun k : MarkedTowerNativeMKey => k.1) same)

theorem marked_tower_native_ENTIRE_sparse_M_table_unique (parentSize marks children : Nat) :
    ((markedTowerNativeMTable parentSize marks children).map Prod.fst).Nodup := by
  have unique := level_native_named_return_coordinate_sparse_key_nodup parentSize marks children true true
  have mapped : (((levelNativeNamedReturnCoordinateSparseTable parentSize marks children true true).map Prod.fst).map
      (markedTowerNativeMKey (parentSize:=parentSize) (children:=children))).Nodup := unique.map (markedTowerNativeMKey (parentSize:=parentSize) (children:=children))
    (fun first second different same => different (marked_tower_native_ENTIRE_M_key_injective first second same))
  simpa only [markedTowerNativeMTable,levelTowerReturnNativeSparseTable,List.map_map,Function.comp_def] using mapped

public theorem fr497_map_values_read {K : Type} (table : FiniteWeightedTable K)
    (f : Int → Int) (zero : f 0=0) (key : K) :
    standaloneCfgDictionaryRead (table.map (fun entry => (entry.1,f entry.2))) key=
      f (standaloneCfgDictionaryRead table key) := by
  induction table with
  | nil => exact zero.symm
  | cons entry rest ih =>
    simp only [List.map_cons,standaloneCfgDictionaryRead]
    by_cases same : entry.1=key
    · rw [ite_eq_left same,ite_eq_left same]
    · rw [ite_eq_right same,ite_eq_right same,ih]

public theorem fr497_map_values_unique {K : Type} (table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) (f : Int → Int) :
    ((table.map (fun entry => (entry.1,f entry.2))).map Prod.fst).Nodup := by
  simpa only [List.map_map,Function.comp_def] using unique

public theorem fr497_production_tmp_unique
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    ((markedTowerNativeWMProductionTmp size marks em sigma sing j depth).map Prod.fst).Nodup := by
  unfold markedTowerNativeWMProductionTmp
  split
  · exact List.nodup_nil
  · exact marked_tower_ENTIRE_literal_histogram_accumulation_unique _

/-- Whole-group integer division follows ALL sparse M keys and child/hard
    combinations, as in the source. Individual key terms are never divided. -/
noncomputable def markedTowerNativeWMProductionDividedGroup
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  (markedTowerNativeWMProductionTmp size marks em sigma sing j depth).map
    (fun entry => (entry.1,entry.2/(Factorial j : Int)))

public theorem fr497_production_divided_group_read
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) :
    weightedTableLookup (markedTowerNativeWMProductionDividedGroup size marks em sigma sing j depth) hist=
      weightedTableLookup (markedTowerNativeWFullKeyDividedGroup size marks em sigma sing j depth) hist := by
  have fullUnique : ((markedTowerNativeWFullKeyTmp size marks em sigma sing j depth).map Prod.fst).Nodup :=
    marked_tower_ENTIRE_literal_histogram_accumulation_unique _
  rw [markedTowerNativeWMProductionDividedGroup,markedTowerNativeWFullKeyDividedGroup,
    ←standalone_cfg_dictionary_read_whole_lookup _
      (fr497_map_values_unique _ (fr497_production_tmp_unique size marks em sigma sing j depth) (fun z => z/(Factorial j : Int))) hist,
    ←standalone_cfg_dictionary_read_whole_lookup _
      (fr497_map_values_unique _ fullUnique (fun z => z/(Factorial j : Int))) hist,
    fr497_map_values_read _ (fun z => z/(Factorial j : Int)) (Int.zero_ediv _) hist,
    fr497_map_values_read _ (fun z => z/(Factorial j : Int)) (Int.zero_ediv _) hist,
    marked_tower_native_ENTIRE_M_production_tmp_FULL_key_tmp size marks em validState sigma sing j depth positive]

/-- ALL original production outer groups, reduced M items and source skips,
    followed by exact group division and literal output accumulation. -/
noncomputable def markedTowerNativeWMProductionOut
    (size marks : Nat) (em : Bool) (depth : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
    markedTowerHistogramAccumulate
      ((List.range (marks-bitValue em+1)).flatMap (fun sigma =>
        (List.range (marks-bitValue em+1)).flatMap (fun j =>
          (List.range size).flatMap (fun sing =>
            markedTowerNativeWMProductionDividedGroup size marks em sigma sing j depth))))
  else []

/-- The full reduced-M production traversal retains the entire independent
    physical-size evaluator at every output query, including absent signatures. -/
theorem marked_tower_native_ENTIRE_M_production_out_physical_size_evaluator
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeWMProductionOut size marks em depth) hist=
      (markedTowerNumericWSizeEvaluator size marks em depth hist : Int) := by
  rw [←marked_tower_native_ENTIRE_FULL_key_out_physical_size_evaluator size marks em depth positive]
  unfold markedTowerNativeWMProductionOut markedTowerNativeWFullKeyOut
  by_cases validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size
  · rw [ite_eq_left validState,ite_eq_left validState,
      marked_tower_ENTIRE_literal_histogram_accumulation_read,marked_tower_ENTIRE_literal_histogram_accumulation_read]
    unfold weightedTableLookup
    simp only [fr497_flatmap_observation]
    apply congrArg List.sum
    apply List.map_congr_left
    intro sigma _
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    apply congrArg List.sum
    apply List.map_congr_left
    intro sing _
    exact fr497_production_divided_group_read size marks em validState sigma sing j depth positive hist
  · rw [ite_eq_right validState,ite_eq_right validState]

theorem marked_tower_native_ENTIRE_M_production_tmp_divmod_no_remainder
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (hist : Fin (depth+1) → Nat)
    (sigmaBound : sigma<marks-bitValue em+1) (arityBound : j<marks-bitValue em+1) :
    let v := standaloneCfgDictionaryRead (markedTowerNativeWMProductionTmp size marks em sigma sing j (depth+1)) hist
    v % (Factorial j : Int)=0 ∧
      v / (Factorial j : Int)=
        (markedTowerNumericWDictionaryDynamicNumerator size marks em sigma j sing (depth+1) hist / Factorial j : Nat) := by
  dsimp only
  rw [marked_tower_native_ENTIRE_M_production_tmp_FULL_key_tmp size marks em validState sigma sing j (depth+1) (by omega)]
  exact marked_tower_native_ENTIRE_FULL_key_tmp_divmod_no_remainder
    size marks em validState sigma sing j depth hist sigmaBound arityBound

/-- BOTH independent original mixed-stock and pointed SOURCE inverse pairs
    retain the whole graph census through the reduced-key W production loops. -/
theorem marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_M_production_out_W_evaluation
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let mixed := markedTowerOriginalMixedEntrySignatureLabels vertices entry marks depth hist
    let source := markedTowerOriginalFullSignatureALLProfilesSourceLabels
      (optionListing vertices) (some entry) (markedTowerReturnedPointedCellMarks entry marks) none depth hist
    (∀ original,mixed.backward (mixed.forward original)=original) ∧
    (∀ numeric,mixed.forward (mixed.backward numeric)=numeric) ∧
    (∀ graph,source.backward (source.forward graph)=graph) ∧
    (∀ code,source.forward (source.backward code)=code) ∧
    (finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩ : Int)=
      standaloneCfgDictionaryRead (markedTowerNativeWMProductionOut vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1)) hist := by
  rw [marked_tower_native_ENTIRE_M_production_out_physical_size_evaluator _ _ _ (depth+1) (by omega)]
  have previous := marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_W_size_evaluation vertices entry marks depth hist
  exact ⟨previous.1,previous.2.1,previous.2.2.1,previous.2.2.2.1,congrArg (fun n : Nat => (n : Int)) previous.2.2.2.2⟩

theorem marked_tower_native_ENTIRE_M_production_out_unique
    (size marks : Nat) (em : Bool) (depth : Nat) :
    ((markedTowerNativeWMProductionOut size marks em depth).map Prod.fst).Nodup := by
  unfold markedTowerNativeWMProductionOut
  split
  · exact marked_tower_ENTIRE_literal_histogram_accumulation_unique _
  · exact List.nodup_nil

/-- Actual W child-call interface; dictionary weights retain source integers. -/
abbrev MarkedTowerNativeWDictionaryTable :=
  (size marks : Nat) → Bool → (depth : Nat) → FiniteWeightedTable (Fin depth → Nat)

noncomputable def markedTowerNativeWReference : MarkedTowerNativeWDictionaryTable :=
  fun size marks em depth => (markedTowerNumericWSparseTable size marks em depth).map
    (fun entry => (entry.1,(entry.2 : Int)))

noncomputable def markedTowerNativeChildOptionsWith (childW : MarkedTowerNativeWDictionaryTable) (row : MarkedTowerNumericChildRow)
    (free proper depth : Nat) (input : Nat×Bool) : FiniteWeightedTable (Fin depth → Nat) :=
  let labelFactor := Binomial free (row.1-row.2.1)*Binomial proper row.2.1*
    (if row.2.2 then row.2.1 else 1)
  if labelFactor=0 then [] else
    (childW row.1 row.2.1 row.2.2 (depth+1)).flatMap (fun entry =>
      let inherited := markedTowerFullExitSignaturePrefix depth entry.1
      if (0<inherited ↔ input.2=true) then
        let lift := standaloneSelfcoreLift input.1 inherited (entry.1 (Fin.last depth))
        if lift=0 then [] else [(fun j => entry.1 j.castSucc,(labelFactor : Int)*entry.2*lift)]
      else [])

noncomputable def markedTowerNativeDynamicChildEntriesWith (childW : MarkedTowerNativeWDictionaryTable) (depth : Nat) :
    List (Nat×Bool) → Nat → Nat → Nat → FiniteWeightedTable (Fin depth → Nat)
  | [],size,proper,_ => if size=0 ∧ proper=0 then [(fun _ => 0,1)] else []
  | input::inputs,size,proper,free =>
    (List.range' 2 (size-1)).flatMap (fun childSize =>
      (List.range' 1 (min proper childSize)).flatMap (fun childMarks =>
        boolListing.elements.flatMap (fun childEntry =>
          weightedTableBind (markedTowerNativeChildOptionsWith childW (childSize,childMarks,childEntry) free proper depth input)
            (fun inherited => markedTowerHistogramShift depth inherited
              (markedTowerNativeDynamicChildEntriesWith childW depth inputs (size-childSize) (proper-childMarks)
                (free-(childSize-childMarks)))))))

noncomputable def markedTowerNativeChildrenRecWith (childW : MarkedTowerNativeWDictionaryTable) (depth : Nat) :
    List (Nat×Bool) → Nat → Nat → Nat → (Fin depth → Nat) → Int → FiniteWeightedTable (Fin depth → Nat)
  | [],size,proper,_,acc,wacc => if size=0 ∧ proper=0 then [(acc,wacc)] else []
  | input::inputs,size,proper,free,acc,wacc =>
    (List.range' 2 (size-1)).flatMap (fun childSize =>
      (List.range' 1 (min proper childSize)).flatMap (fun childMarks =>
        boolListing.elements.flatMap (fun childEntry =>
          (markedTowerNativeChildOptionsWith childW (childSize,childMarks,childEntry) free proper depth input).flatMap
            (fun entry => markedTowerNativeChildrenRecWith childW depth inputs (size-childSize) (proper-childMarks)
              (free-(childSize-childMarks)) (fun j => acc j+entry.1 j) (wacc*entry.2)))))

noncomputable def markedTowerNativeChildrenDictionaryWith (childW : MarkedTowerNativeWDictionaryTable) (depth : Nat)
    (inputs : List (Nat×Bool)) (size proper free : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  markedTowerHistogramAccumulate (markedTowerNativeChildrenRecWith childW depth inputs size proper free (fun _ => 0) 1)

noncomputable def markedTowerNativeWMItemEntriesWith (childW : MarkedTowerNativeWDictionaryTable)
    (size marks : Nat) (em : Bool) (sigma sing depth : Nat)
    (entry : MarkedTowerNativeMKey × Int) : FiniteWeightedTable (Fin depth → Nat) :=
  let combs := markedTowerNativeChildrenDictionaryWith childW depth entry.1.2
    (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
  if combs=[] then [] else
    (markedTowerNativeHardHistogramEntries entry.1.1 depth).flatMap (fun h =>
      let base := (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)*entry.2*h.2
      if base=0 then [] else weightedTableScale base (markedTowerHistogramShift depth h.1 combs))

noncomputable def markedTowerNativeWMProductionTmpWith (childW : MarkedTowerNativeWDictionaryTable)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  if MarkedTowerNativeWGroupRejected size marks em sigma sing j ∨
      markedTowerNumericWParentLabelFactor size marks em sigma sing=0 then [] else
    markedTowerHistogramAccumulate ((markedTowerNativeMTable (sing+sigma+j+1) sigma j).flatMap
      (markedTowerNativeWMItemEntriesWith childW size marks em sigma sing depth))

noncomputable def markedTowerNativeWMProductionDividedGroupWith (childW : MarkedTowerNativeWDictionaryTable)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  (markedTowerNativeWMProductionTmpWith childW size marks em sigma sing j depth).map
    (fun entry => (entry.1,entry.2/(Factorial j : Int)))

noncomputable def markedTowerNativeWMProductionOutWith (childW : MarkedTowerNativeWDictionaryTable)
    (size marks : Nat) (em : Bool) (depth : Nat) : FiniteWeightedTable (Fin depth → Nat) :=
  if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
    markedTowerHistogramAccumulate
      ((List.range (marks-bitValue em+1)).flatMap (fun sigma =>
        (List.range (marks-bitValue em+1)).flatMap (fun j =>
          (List.range size).flatMap (fun sing =>
            markedTowerNativeWMProductionDividedGroupWith childW size marks em sigma sing j depth))))
  else []

public theorem fr498_flatmap_observation {I K : Type} (rows : List I)
    (table : I → FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (rows.flatMap table) observe=
      (rows.map (fun row => weightedTableObservation (table row) observe)).sum := by
  exact flat_map_weight_sum_integer rows table (fun entry => entry.2*observe entry.1)

theorem marked_tower_native_ENTIRE_children_rec_With_accumulators
    (childW : MarkedTowerNativeWDictionaryTable) (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat)
    (acc : Fin depth → Nat) (wacc : Int) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeChildrenRecWith childW depth inputs size proper free acc wacc) observe=
      wacc*weightedTableObservation (markedTowerNativeDynamicChildEntriesWith childW depth inputs size proper free)
        (fun hist => observe (fun j => acc j+hist j)) := by
  induction inputs generalizing size proper free acc wacc observe with
  | nil =>
    simp only [markedTowerNativeChildrenRecWith,markedTowerNativeDynamicChildEntriesWith]
    by_cases empty : size=0 ∧ proper=0
    · rw [ite_eq_left empty,ite_eq_left empty]
      simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Int.add_zero,Int.one_mul,Nat.add_zero]
    · rw [ite_eq_right empty,ite_eq_right empty]; exact (Int.mul_zero _).symm
  | cons input inputs ih =>
    simp only [markedTowerNativeChildrenRecWith,markedTowerNativeDynamicChildEntriesWith]
    rw [fr498_flatmap_observation,fr498_flatmap_observation,←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro childSize _
    rw [fr498_flatmap_observation,fr498_flatmap_observation,←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro childMarks _
    rw [fr498_flatmap_observation,fr498_flatmap_observation,←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro childEntry _
    rw [fr498_flatmap_observation,weighted_table_bind_observation]
    unfold weightedTableObservation
    rw [←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro child _
    change weightedTableObservation
      (markedTowerNativeChildrenRecWith childW depth inputs (size-childSize) (proper-childMarks)
        (free-(childSize-childMarks)) (fun j => acc j+child.1 j) (wacc*child.2)) observe=
      wacc*(child.2*weightedTableObservation
        (markedTowerHistogramShift depth child.1
          (markedTowerNativeDynamicChildEntriesWith childW depth inputs (size-childSize) (proper-childMarks)
            (free-(childSize-childMarks)))) (fun hist => observe (fun j => acc j+hist j)))
    rw [ih,markedTowerHistogramShift,weighted_table_pushforward_observation,Int.mul_assoc]
    apply congrArg (fun value => wacc*(child.2*value))
    apply weighted_table_observation_congr
    intro hist
    apply congrArg observe
    funext j
    exact Nat.add_assoc _ _ _

public theorem fr498_reference_options (row : MarkedTowerNumericChildRow)
    (free proper depth : Nat) (input : Nat×Bool) :
    markedTowerNativeChildOptionsWith markedTowerNativeWReference row free proper depth input=
      markedTowerNativeChildOptions row free proper depth input := by
  simp only [markedTowerNativeChildOptionsWith,markedTowerNativeWReference,
    markedTowerNativeChildOptions,List.flatMap_map]

public theorem fr498_reference_children (depth : Nat) (inputs : List (Nat×Bool))
    (size proper free : Nat) (acc : Fin depth → Nat) (wacc : Int) :
    markedTowerNativeChildrenRecWith markedTowerNativeWReference depth inputs size proper free acc wacc=
      markedTowerNativeChildrenRec depth inputs size proper free acc wacc := by
  induction inputs generalizing size proper free acc wacc with
  | nil => rfl
  | cons input inputs ih =>
    simp only [markedTowerNativeChildrenRecWith,markedTowerNativeChildrenRec,fr498_reference_options,ih]

public theorem fr498_reference_out (size marks : Nat) (em : Bool) (depth : Nat) :
    markedTowerNativeWMProductionOutWith markedTowerNativeWReference size marks em depth=
      markedTowerNativeWMProductionOut size marks em depth := by
  have item : ∀ sigma sing,
      markedTowerNativeWMItemEntriesWith markedTowerNativeWReference size marks em sigma sing depth=
        markedTowerNativeWMItemEntries size marks em sigma sing depth := by
    intro sigma sing
    funext entry
    simp only [markedTowerNativeWMItemEntriesWith,markedTowerNativeWMItemEntries,
      markedTowerNativeChildrenDictionaryWith,markedTowerNativeChildrenDictionary,fr498_reference_children]
    rfl
  simp only [markedTowerNativeWMProductionOutWith,markedTowerNativeWMProductionOut,
    markedTowerNativeWMProductionDividedGroupWith,markedTowerNativeWMProductionDividedGroup,
    markedTowerNativeWMProductionTmpWith,markedTowerNativeWMProductionTmp,
    item]

public theorem fr498_option_item (factor : Int) (input : Nat×Bool) (depth : Nat)
    (entry : (Fin (depth+1) → Nat)×Int) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation
      (let inherited := markedTowerFullExitSignaturePrefix depth entry.1
       if (0<inherited ↔ input.2=true) then
         let lift := standaloneSelfcoreLift input.1 inherited (entry.1 (Fin.last depth))
         if lift=0 then [] else [(fun j => entry.1 j.castSucc,factor*entry.2*lift)]
       else []) observe =
    entry.2 * (factor *
      (if (0<markedTowerFullExitSignaturePrefix depth entry.1 ↔ input.2=true) then
        standaloneSelfcoreLift input.1 (markedTowerFullExitSignaturePrefix depth entry.1)
          (entry.1 (Fin.last depth)) else 0) * observe (fun j => entry.1 j.castSucc)) := by
  dsimp only
  split
  · rename_i gate
    split
    · rename_i zero
      rw [zero,Int.mul_zero,Int.zero_mul,Int.mul_zero]; rfl
    · simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
      ac_rfl
  · rename_i gate
    rw [Int.mul_zero,Int.zero_mul,Int.mul_zero]; rfl

theorem marked_tower_native_ENTIRE_child_options_With_observation_congr
    (first second : MarkedTowerNativeWDictionaryTable) (row : MarkedTowerNumericChildRow)
    (free proper depth : Nat) (input : Nat×Bool)
    (agree : ∀ observe,weightedTableObservation (first row.1 row.2.1 row.2.2 (depth+1)) observe=
      weightedTableObservation (second row.1 row.2.1 row.2.2 (depth+1)) observe)
    (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeChildOptionsWith first row free proper depth input) observe=
      weightedTableObservation (markedTowerNativeChildOptionsWith second row free proper depth input) observe := by
  unfold markedTowerNativeChildOptionsWith
  dsimp only
  by_cases zero : Binomial free (row.1-row.2.1)*Binomial proper row.2.1*
      (if row.2.2 then row.2.1 else 1)=0
  · rw [ite_eq_left zero,ite_eq_left zero]
  · rw [ite_eq_right zero,ite_eq_right zero,fr498_flatmap_observation,fr498_flatmap_observation]
    simp only [fr498_option_item]
    exact agree (fun signature =>
      (Binomial free (row.1-row.2.1)*Binomial proper row.2.1*
        (if row.2.2 then row.2.1 else 1) : Nat) *
      (if (0<markedTowerFullExitSignaturePrefix depth signature ↔ input.2=true) then
        standaloneSelfcoreLift input.1 (markedTowerFullExitSignaturePrefix depth signature)
          (signature (Fin.last depth)) else 0) * observe (fun j => signature j.castSucc))

/-- Every literal child-size loop consumes a strict subpopulation of its parent.
    This bound holds before any alphabet or graph-count assumption. -/
theorem marked_tower_native_ENTIRE_traversed_child_physical_size_smaller
    (parent remaining child : Nat) (remainingBound : remaining<parent)
    (member : child∈List.range' 2 (remaining-1)) : child<parent := by
  have bounds := List.mem_range'.mp member
  omega

theorem marked_tower_native_ENTIRE_dynamic_children_With_smaller_congr
    (first second : MarkedTowerNativeWDictionaryTable) (parent depth : Nat)
    (agree : ∀ child,child<parent → ∀ marks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (first child marks em childDepth) observe=
        weightedTableObservation (second child marks em childDepth) observe)
    (inputs : List (Nat×Bool)) (remaining proper free : Nat) (small : remaining<parent)
    (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeDynamicChildEntriesWith first depth inputs remaining proper free) observe=
      weightedTableObservation (markedTowerNativeDynamicChildEntriesWith second depth inputs remaining proper free) observe := by
  induction inputs generalizing remaining proper free observe with
  | nil => rfl
  | cons input inputs ih =>
    simp only [markedTowerNativeDynamicChildEntriesWith,fr498_flatmap_observation]
    apply congrArg List.sum
    apply List.map_congr_left
    intro childSize sizeMember
    have childSmall := marked_tower_native_ENTIRE_traversed_child_physical_size_smaller
      parent remaining childSize small sizeMember
    apply congrArg List.sum
    apply List.map_congr_left
    intro childMarks _
    apply congrArg List.sum
    apply List.map_congr_left
    intro childEntry _
    rw [weighted_table_bind_observation,weighted_table_bind_observation]
    calc
      _=weightedTableObservation
          (markedTowerNativeChildOptionsWith first (childSize,childMarks,childEntry) free proper depth input)
          (fun inherited => weightedTableObservation
            (markedTowerHistogramShift depth inherited
              (markedTowerNativeDynamicChildEntriesWith second depth inputs (remaining-childSize)
                (proper-childMarks) (free-(childSize-childMarks)))) observe) := by
        apply weighted_table_observation_congr
        intro inherited
        rw [markedTowerHistogramShift,markedTowerHistogramShift,
          weighted_table_pushforward_observation,weighted_table_pushforward_observation]
        exact ih _ _ _ (by omega) _
      _=_ := marked_tower_native_ENTIRE_child_options_With_observation_congr first second
        (childSize,childMarks,childEntry) free proper depth input
        (agree childSize childSmall childMarks childEntry (depth+1) (by omega)) _

theorem marked_tower_native_ENTIRE_children_dictionary_With_smaller_congr
    (first second : MarkedTowerNativeWDictionaryTable) (parent depth : Nat)
    (agree : ∀ child,child<parent → ∀ marks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (first child marks em childDepth) observe=
        weightedTableObservation (second child marks em childDepth) observe)
    (inputs : List (Nat×Bool)) (remaining proper free : Nat) (small : remaining<parent)
    (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeChildrenDictionaryWith first depth inputs remaining proper free) observe=
      weightedTableObservation (markedTowerNativeChildrenDictionaryWith second depth inputs remaining proper free) observe := by
  rw [markedTowerNativeChildrenDictionaryWith,markedTowerNativeChildrenDictionaryWith,
    marked_tower_ENTIRE_literal_histogram_accumulation_observation,
    marked_tower_ENTIRE_literal_histogram_accumulation_observation,
    marked_tower_native_ENTIRE_children_rec_With_accumulators,
    marked_tower_native_ENTIRE_children_rec_With_accumulators]
  rw [marked_tower_native_ENTIRE_dynamic_children_With_smaller_congr first second parent depth
    agree inputs remaining proper free small]

public theorem fr498_zero_sum {A : Type} (rows : List A) :
    (rows.map (fun _ => (0 : Int))).sum=0 := by
  induction rows with
  | nil => rfl
  | cons a tail ih => simp only [List.map_cons,List.sum_cons,ih,Int.zero_add]

public theorem fr498_M_item_observation
    (childW : MarkedTowerNativeWDictionaryTable) (size marks : Nat) (em : Bool) (sigma sing depth : Nat)
    (entry : MarkedTowerNativeMKey × Int) (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeWMItemEntriesWith childW size marks em sigma sing depth entry) observe=
      weightedTableObservation
        (weightedTableScale ((markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)*entry.2)
          (weightedTableBind (markedTowerNativeHardHistogramEntries entry.1.1 depth) (fun h =>
            markedTowerHistogramShift depth h (markedTowerNativeChildrenDictionaryWith childW depth entry.1.2
              (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))))))) observe := by
  unfold markedTowerNativeWMItemEntriesWith
  dsimp only
  rw [weighted_table_scale_observation,weighted_table_bind_observation]
  by_cases empty : markedTowerNativeChildrenDictionaryWith childW depth entry.1.2
      (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))=[]
  · rw [ite_eq_left empty]
    simp only [empty,markedTowerHistogramShift,weightedTablePushforward,List.map_nil,
      weightedTableObservation,List.sum_nil,Int.mul_zero]
    rw [fr498_zero_sum,Int.mul_zero]
  · rw [ite_eq_right empty,fr498_flatmap_observation]
    unfold weightedTableObservation
    rw [←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    dsimp only
    by_cases zero : (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)*entry.2*h.2=0
    · rw [ite_eq_left zero]
      simp only [List.map_nil,List.sum_nil]
      rw [←Int.mul_assoc,zero,Int.zero_mul]
    · rw [ite_eq_right zero]
      exact (weighted_table_scale_observation _ _ observe).trans (Int.mul_assoc _ _ _)

public theorem fr498_map_values_read {K : Type} (table : FiniteWeightedTable K)
    (f : Int → Int) (zero : f 0=0) (key : K) :
    standaloneCfgDictionaryRead (table.map (fun entry => (entry.1,f entry.2))) key=
      f (standaloneCfgDictionaryRead table key) := by
  induction table with
  | nil => exact zero.symm
  | cons entry rest ih =>
    simp only [List.map_cons,standaloneCfgDictionaryRead]
    by_cases same : entry.1=key
    · rw [ite_eq_left same,ite_eq_left same]
    · rw [ite_eq_right same,ite_eq_right same,ih]

public theorem fr498_map_values_unique {K : Type} (table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) (f : Int → Int) :
    ((table.map (fun entry => (entry.1,f entry.2))).map Prod.fst).Nodup := by
  simpa only [List.map_map,Function.comp_def] using unique

public theorem fr498_tmp_unique (childW : MarkedTowerNativeWDictionaryTable)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    ((markedTowerNativeWMProductionTmpWith childW size marks em sigma sing j depth).map Prod.fst).Nodup := by
  unfold markedTowerNativeWMProductionTmpWith
  split
  · exact List.nodup_nil
  · exact marked_tower_ENTIRE_literal_histogram_accumulation_unique _

theorem marked_tower_native_ENTIRE_production_tmp_With_smaller_observation_congr
    (first second : MarkedTowerNativeWDictionaryTable) (size marks : Nat) (em : Bool)
    (positiveSize : 0<size) (sigma sing j depth : Nat)
    (agree : ∀ child,child<size → ∀ marks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (first child marks em childDepth) observe=
        weightedTableObservation (second child marks em childDepth) observe)
    (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeWMProductionTmpWith first size marks em sigma sing j depth) observe=
      weightedTableObservation (markedTowerNativeWMProductionTmpWith second size marks em sigma sing j depth) observe := by
  unfold markedTowerNativeWMProductionTmpWith
  by_cases skipped : MarkedTowerNativeWGroupRejected size marks em sigma sing j ∨
      markedTowerNumericWParentLabelFactor size marks em sigma sing=0
  · rw [ite_eq_left skipped,ite_eq_left skipped]
  · rw [ite_eq_right skipped,ite_eq_right skipped,
      marked_tower_ENTIRE_literal_histogram_accumulation_observation,
      marked_tower_ENTIRE_literal_histogram_accumulation_observation,
      fr498_flatmap_observation,fr498_flatmap_observation]
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    rw [fr498_M_item_observation,fr498_M_item_observation,
      weighted_table_scale_observation,weighted_table_scale_observation,
      weighted_table_bind_observation,weighted_table_bind_observation]
    apply congrArg (fun z => (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)*entry.2*z)
    apply weighted_table_observation_congr
    intro h
    rw [markedTowerHistogramShift,markedTowerHistogramShift,
      weighted_table_pushforward_observation,weighted_table_pushforward_observation]
    exact marked_tower_native_ENTIRE_children_dictionary_With_smaller_congr first second size depth
      agree entry.1.2 (size-1-sigma-sing) (marks-bitValue em-sigma)
      (size-marks-(sing+bitValue (!em))) (by omega) _

theorem marked_tower_native_ENTIRE_production_tmp_With_smaller_read_congr
    (first second : MarkedTowerNativeWDictionaryTable) (size marks : Nat) (em : Bool)
    (positiveSize : 0<size) (sigma sing j depth : Nat)
    (agree : ∀ child,child<size → ∀ marks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (first child marks em childDepth) observe=
        weightedTableObservation (second child marks em childDepth) observe)
    (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeWMProductionTmpWith first size marks em sigma sing j depth) hist=
      standaloneCfgDictionaryRead (markedTowerNativeWMProductionTmpWith second size marks em sigma sing j depth) hist := by
  rw [standalone_cfg_dictionary_read_whole_lookup _ (fr498_tmp_unique first size marks em sigma sing j depth),
    standalone_cfg_dictionary_read_whole_lookup _ (fr498_tmp_unique second size marks em sigma sing j depth)]
  exact marked_tower_native_ENTIRE_production_tmp_With_smaller_observation_congr
    first second size marks em positiveSize sigma sing j depth agree _

public theorem fr498_divided_group_congr
    (first second : MarkedTowerNativeWDictionaryTable) (size marks : Nat) (em : Bool)
    (positiveSize : 0<size) (sigma sing j depth : Nat)
    (agree : ∀ child,child<size → ∀ marks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (first child marks em childDepth) observe=
        weightedTableObservation (second child marks em childDepth) observe)
    (hist : Fin depth → Nat) :
    weightedTableLookup (markedTowerNativeWMProductionDividedGroupWith first size marks em sigma sing j depth) hist=
      weightedTableLookup (markedTowerNativeWMProductionDividedGroupWith second size marks em sigma sing j depth) hist := by
  rw [markedTowerNativeWMProductionDividedGroupWith,markedTowerNativeWMProductionDividedGroupWith,
    ←standalone_cfg_dictionary_read_whole_lookup _
      (fr498_map_values_unique _ (fr498_tmp_unique first size marks em sigma sing j depth) (fun z => z/(Factorial j : Int))) hist,
    ←standalone_cfg_dictionary_read_whole_lookup _
      (fr498_map_values_unique _ (fr498_tmp_unique second size marks em sigma sing j depth) (fun z => z/(Factorial j : Int))) hist,
    fr498_map_values_read _ (fun z => z/(Factorial j : Int)) (Int.zero_ediv _) hist,
    fr498_map_values_read _ (fun z => z/(Factorial j : Int)) (Int.zero_ediv _) hist,
    marked_tower_native_ENTIRE_production_tmp_With_smaller_read_congr
      first second size marks em positiveSize sigma sing j depth agree]

/-- The entire source-shaped W traversal depends only on strictly smaller
    physical child calls, including all early guards and exact whole-group division. -/
theorem marked_tower_native_ENTIRE_production_out_With_smaller_read_congr
    (first second : MarkedTowerNativeWDictionaryTable) (size marks : Nat) (em : Bool) (depth : Nat)
    (agree : ∀ child,child<size → ∀ marks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (first child marks em childDepth) observe=
        weightedTableObservation (second child marks em childDepth) observe)
    (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeWMProductionOutWith first size marks em depth) hist=
      standaloneCfgDictionaryRead (markedTowerNativeWMProductionOutWith second size marks em depth) hist := by
  unfold markedTowerNativeWMProductionOutWith
  by_cases valid : bitValue em≤marks ∧ marks+bitValue (!em)≤size
  · have positiveSize : 0<size := by
      cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at valid <;> omega
    rw [ite_eq_left valid,ite_eq_left valid,
      marked_tower_ENTIRE_literal_histogram_accumulation_read,
      marked_tower_ENTIRE_literal_histogram_accumulation_read]
    unfold weightedTableLookup
    simp only [fr498_flatmap_observation]
    apply congrArg List.sum
    apply List.map_congr_left
    intro sigma _
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    apply congrArg List.sum
    apply List.map_congr_left
    intro sing _
    exact fr498_divided_group_congr first second size marks em positiveSize sigma sing j depth agree hist
  · rw [ite_eq_right valid,ite_eq_right valid]

theorem marked_tower_native_ENTIRE_production_out_With_unique
    (childW : MarkedTowerNativeWDictionaryTable) (size marks : Nat) (em : Bool) (depth : Nat) :
    ((markedTowerNativeWMProductionOutWith childW size marks em depth).map Prod.fst).Nodup := by
  unfold markedTowerNativeWMProductionOutWith
  split
  · exact marked_tower_ENTIRE_literal_histogram_accumulation_unique _
  · exact List.nodup_nil

public theorem fr498_reference_read (size marks : Nat) (em : Bool)
    (depth : Nat) (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeWReference size marks em depth) hist=
      (markedTowerNumericWSizeEvaluator size marks em depth hist : Int) := by
  have castRead : ∀ table : List ((Fin depth → Nat)×Nat),
      standaloneCfgDictionaryRead (table.map (fun entry => (entry.1,(entry.2 : Int)))) hist=
        (markedTowerNumericWSparseRead table hist : Int) := by
    intro table
    induction table with
    | nil => rfl
    | cons entry rest ih =>
      simp only [List.map_cons,standaloneCfgDictionaryRead,markedTowerNumericWSparseRead]
      by_cases same : entry.1=hist
      · rw [ite_eq_left same,ite_eq_left same]
      · rw [ite_eq_right same,ite_eq_right same,ih]
  exact (castRead _).trans (congrArg (fun n : Nat => (n : Int))
    (marked_tower_numeric_W_ENTIRE_sparse_getter_exact size marks em depth hist))

public theorem fr498_reference_unique (size marks : Nat) (em : Bool) (depth : Nat) :
    ((markedTowerNativeWReference size marks em depth).map Prod.fst).Nodup := by
  simpa only [markedTowerNativeWReference,List.map_map,Function.comp_def] using
    marked_tower_numeric_W_ENTIRE_sparse_keys_unique size marks em depth

/-- Actual recursive production execution. The fuel is a termination witness;
    every traversed W call uses a strictly smaller physical population. -/
noncomputable def markedTowerNativeWProductionFuel : Nat → MarkedTowerNativeWDictionaryTable
  | 0 => fun _ _ _ _ => []
  | fuel+1 => markedTowerNativeWMProductionOutWith (markedTowerNativeWProductionFuel fuel)

theorem marked_tower_native_ENTIRE_recursive_production_unique
    (fuel size marks : Nat) (em : Bool) (depth : Nat) :
    ((markedTowerNativeWProductionFuel fuel size marks em depth).map Prod.fst).Nodup := by
  cases fuel with
  | zero => exact List.nodup_nil
  | succ fuel => exact marked_tower_native_ENTIRE_production_out_With_unique _ size marks em depth

/-- All physical sizes and all queries, with sufficient physical-size fuel;
    no finite-prefix test or independently tabulated child read supplies execution. -/
theorem marked_tower_native_ENTIRE_recursive_production_fuel_exact
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (hist : Fin depth → Nat) (enough : size≤fuel) :
    standaloneCfgDictionaryRead (markedTowerNativeWProductionFuel fuel size marks em depth) hist=
      (markedTowerNumericWSizeEvaluator size marks em depth hist : Int) := by
  induction fuel generalizing size marks em depth with
  | zero =>
    have empty : size=0 := by omega
    subst size
    have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤0) := by
      cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] <;> omega
    have known := marked_tower_native_ENTIRE_M_production_out_physical_size_evaluator 0 marks em depth positive hist
    simpa only [markedTowerNativeWMProductionOut,ite_eq_right invalid,
      markedTowerNativeWProductionFuel,standaloneCfgDictionaryRead] using known
  | succ fuel ih =>
    change standaloneCfgDictionaryRead
      (markedTowerNativeWMProductionOutWith (markedTowerNativeWProductionFuel fuel) size marks em depth) hist=_
    calc
      _=standaloneCfgDictionaryRead
          (markedTowerNativeWMProductionOutWith markedTowerNativeWReference size marks em depth) hist := by
        apply marked_tower_native_ENTIRE_production_out_With_smaller_read_congr
        intro child small childMarks childEntry childDepth childPositive observe
        apply weighted_table_lookup_observation_ext
        intro childHist
        rw [←standalone_cfg_dictionary_read_whole_lookup _
            (marked_tower_native_ENTIRE_recursive_production_unique fuel child childMarks childEntry childDepth),
          ←standalone_cfg_dictionary_read_whole_lookup _
            (fr498_reference_unique child childMarks childEntry childDepth),
          fr498_reference_read,ih child childMarks childEntry childDepth childPositive childHist (by omega)]
      _=_ := by
        rw [fr498_reference_out]
        exact marked_tower_native_ENTIRE_M_production_out_physical_size_evaluator size marks em depth positive hist

noncomputable def markedTowerNativeWProduction : MarkedTowerNativeWDictionaryTable :=
  fun size marks em depth => markedTowerNativeWProductionFuel size size marks em depth

theorem marked_tower_native_ENTIRE_recursive_production_physical_size_exact
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth) (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeWProduction size marks em depth) hist=
      (markedTowerNumericWSizeEvaluator size marks em depth hist : Int) :=
  marked_tower_native_ENTIRE_recursive_production_fuel_exact size size marks em depth positive hist (Nat.le_refl size)

/-- BOTH independent original mixed-stock and pointed SOURCE inverse pairs
    join the whole census to genuine recursively executed production W calls. -/
theorem marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_recursive_production_W
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let mixed := markedTowerOriginalMixedEntrySignatureLabels vertices entry marks depth hist
    let source := markedTowerOriginalFullSignatureALLProfilesSourceLabels
      (optionListing vertices) (some entry) (markedTowerReturnedPointedCellMarks entry marks) none depth hist
    (∀ original,mixed.backward (mixed.forward original)=original) ∧
    (∀ numeric,mixed.forward (mixed.backward numeric)=numeric) ∧
    (∀ graph,source.backward (source.forward graph)=graph) ∧
    (∀ code,source.forward (source.backward code)=code) ∧
    (finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩ : Int)=
      standaloneCfgDictionaryRead (markedTowerNativeWProduction vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1)) hist := by
  rw [marked_tower_native_ENTIRE_recursive_production_physical_size_exact _ _ _ (depth+1) (by omega)]
  have previous := marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_W_size_evaluation vertices entry marks depth hist
  exact ⟨previous.1,previous.2.1,previous.2.2.1,previous.2.2.2.1,congrArg (fun n : Nat => (n : Int)) previous.2.2.2.2⟩

public theorem fr498_reference_tmp (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    markedTowerNativeWMProductionTmpWith markedTowerNativeWReference size marks em sigma sing j depth=
      markedTowerNativeWMProductionTmp size marks em sigma sing j depth := by
  have item : markedTowerNativeWMItemEntriesWith markedTowerNativeWReference size marks em sigma sing depth=
      markedTowerNativeWMItemEntries size marks em sigma sing depth := by
    funext entry
    simp only [markedTowerNativeWMItemEntriesWith,markedTowerNativeWMItemEntries,
      markedTowerNativeChildrenDictionaryWith,markedTowerNativeChildrenDictionary,fr498_reference_children]
    rfl
  simp only [markedTowerNativeWMProductionTmpWith,markedTowerNativeWMProductionTmp,item]

/-- The integers actually assembled using recursive W calls have no remainder
    at the source's single whole-group J! division. -/
theorem marked_tower_native_ENTIRE_recursive_production_tmp_divmod_no_remainder
    (fuel size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size) (enough : size≤fuel+1)
    (sigma sing j depth : Nat) (hist : Fin (depth+1) → Nat)
    (sigmaBound : sigma<marks-bitValue em+1) (arityBound : j<marks-bitValue em+1) :
    let v := standaloneCfgDictionaryRead
      (markedTowerNativeWMProductionTmpWith (markedTowerNativeWProductionFuel fuel)
        size marks em sigma sing j (depth+1)) hist
    v % (Factorial j : Int)=0 ∧
      v / (Factorial j : Int)=
        (markedTowerNumericWDictionaryDynamicNumerator size marks em sigma j sing (depth+1) hist / Factorial j : Nat) := by
  dsimp only
  have positiveSize : 0<size := by
    cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at validState <;> omega
  have same := marked_tower_native_ENTIRE_production_tmp_With_smaller_read_congr
    (markedTowerNativeWProductionFuel fuel) markedTowerNativeWReference
    size marks em positiveSize sigma sing j (depth+1) (by
      intro child small childMarks childEntry childDepth childPositive observe
      apply weighted_table_lookup_observation_ext
      intro childHist
      rw [←standalone_cfg_dictionary_read_whole_lookup _
          (marked_tower_native_ENTIRE_recursive_production_unique fuel child childMarks childEntry childDepth),
        ←standalone_cfg_dictionary_read_whole_lookup _
          (fr498_reference_unique child childMarks childEntry childDepth),fr498_reference_read,
        marked_tower_native_ENTIRE_recursive_production_fuel_exact fuel child childMarks childEntry
          childDepth childPositive childHist (by omega)]) hist
  rw [same,fr498_reference_tmp]
  exact marked_tower_native_ENTIRE_M_production_tmp_divmod_no_remainder size marks em validState
    sigma sing j depth hist sigmaBound arityBound


open Classical

public theorem fr499_flatmap_congr {I A : Type} (rows : List I) (first second : I → List A)
    (same : ∀ i∈rows,first i=second i) : rows.flatMap first=rows.flatMap second := by
  induction rows with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons,List.flatMap_cons,same i List.mem_cons_self,
      ih (fun j member => same j (List.mem_cons_of_mem _ member))]

public theorem fr499_children_equal (first second : MarkedTowerNativeWDictionaryTable)
    (parent depth : Nat)
    (agree : ∀ child,child<parent → ∀ marks em childDepth,
      first child marks em childDepth=second child marks em childDepth)
    (inputs : List (Nat×Bool)) (remaining proper free : Nat) (small : remaining<parent)
    (acc : Fin depth → Nat) (weight : Int) :
    markedTowerNativeChildrenRecWith first depth inputs remaining proper free acc weight=
      markedTowerNativeChildrenRecWith second depth inputs remaining proper free acc weight := by
  induction inputs generalizing remaining proper free acc weight with
  | nil => rfl
  | cons input inputs ih =>
    simp only [markedTowerNativeChildrenRecWith]
    apply fr499_flatmap_congr
    intro childSize member
    have smaller := marked_tower_native_ENTIRE_traversed_child_physical_size_smaller parent remaining childSize small member
    apply fr499_flatmap_congr
    intro childMarks _
    apply fr499_flatmap_congr
    intro childEntry _
    have options : markedTowerNativeChildOptionsWith first (childSize,childMarks,childEntry) free proper depth input=
        markedTowerNativeChildOptionsWith second (childSize,childMarks,childEntry) free proper depth input := by
      simp only [markedTowerNativeChildOptionsWith,agree childSize smaller]
    rw [options]
    apply fr499_flatmap_congr
    intro entry _
    exact ih _ _ _ (by omega) _ _

/-- Exact table congruence, retaining dictionary order and zero rows. -/
theorem marked_tower_native_ENTIRE_production_out_smaller_table_congr
    (first second : MarkedTowerNativeWDictionaryTable) (size marks : Nat) (em : Bool) (depth : Nat)
    (agree : ∀ child,child<size → ∀ marks em childDepth,
      first child marks em childDepth=second child marks em childDepth) :
    markedTowerNativeWMProductionOutWith first size marks em depth=
      markedTowerNativeWMProductionOutWith second size marks em depth := by
  unfold markedTowerNativeWMProductionOutWith
  by_cases valid : bitValue em≤marks ∧ marks+bitValue (!em)≤size
  · have positive : 0<size := by
      cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at valid <;> omega
    have item : ∀ sigma sing,
        markedTowerNativeWMItemEntriesWith first size marks em sigma sing depth=
          markedTowerNativeWMItemEntriesWith second size marks em sigma sing depth := by
      intro sigma sing
      funext entry
      have children := fr499_children_equal first second size depth agree entry.1.2
        (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
        (by omega) (fun _ => 0) 1
      simp only [markedTowerNativeWMItemEntriesWith,markedTowerNativeChildrenDictionaryWith,children]
      rfl
    simp only [ite_eq_left valid,markedTowerNativeWMProductionDividedGroupWith,
      markedTowerNativeWMProductionTmpWith,item]
  · rw [ite_eq_right valid,ite_eq_right valid]

public theorem fr499_zero_size (fuel marks : Nat) (em : Bool) (depth : Nat) :
    markedTowerNativeWProductionFuel fuel 0 marks em depth=[] := by
  have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤0) := by
    cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] <;> omega
  cases fuel <;> simp only [markedTowerNativeWProductionFuel,markedTowerNativeWMProductionOutWith,ite_eq_right invalid]

/-- All sufficient bounds execute the SAME entire table, not only equal reads. -/
theorem marked_tower_native_ENTIRE_recursive_production_fuel_table_stable
    (fuel other size marks : Nat) (em : Bool) (depth : Nat)
    (enough : size≤fuel) (otherEnough : size≤other) :
    markedTowerNativeWProductionFuel fuel size marks em depth=
      markedTowerNativeWProductionFuel other size marks em depth := by
  induction fuel generalizing other size marks em depth with
  | zero =>
    have zero : size=0 := by omega
    subst size
    rw [fr499_zero_size,fr499_zero_size]
  | succ fuel ih =>
    cases other with
    | zero =>
      have zero : size=0 := by omega
      subst size
      rw [fr499_zero_size,fr499_zero_size]
    | succ other =>
      apply marked_tower_native_ENTIRE_production_out_smaller_table_congr
      intro child smaller childMarks childEntry childDepth
      exact ih other child childMarks childEntry childDepth (by omega) (by omega)

/-- The complete uncached production table satisfies its actual recursive body. -/
theorem marked_tower_native_ENTIRE_recursive_production_table_equation
    (size marks : Nat) (em : Bool) (depth : Nat) :
    markedTowerNativeWProduction size marks em depth=
      markedTowerNativeWMProductionOutWith markedTowerNativeWProduction size marks em depth := by
  calc
    _=markedTowerNativeWProductionFuel (size+1) size marks em depth :=
      marked_tower_native_ENTIRE_recursive_production_fuel_table_stable size (size+1) size marks em depth (by omega) (by omega)
    _=_ := by
      apply marked_tower_native_ENTIRE_production_out_smaller_table_congr
      intro child smaller childMarks childEntry childDepth
      exact marked_tower_native_ENTIRE_recursive_production_fuel_table_stable size child child childMarks childEntry childDepth
        (by omega) (by omega)

abbrev MarkedTowerWCacheKey := Nat×Nat×Bool×Nat
abbrev MarkedTowerWCacheEntry := (key : MarkedTowerWCacheKey) × FiniteWeightedTable (Fin key.2.2.2 → Nat)
abbrev MarkedTowerWCache := List MarkedTowerWCacheEntry

noncomputable def markedTowerWCacheFind (key : MarkedTowerWCacheKey) : MarkedTowerWCache →
    Option (FiniteWeightedTable (Fin key.2.2.2 → Nat))
  | [] => none
  | entry::rest => if same : entry.1=key then some (same ▸ entry.2) else markedTowerWCacheFind key rest

noncomputable def markedTowerWCacheStore (key : MarkedTowerWCacheKey)
    (table : FiniteWeightedTable (Fin key.2.2.2 → Nat)) (cache : MarkedTowerWCache) : MarkedTowerWCache :=
  ⟨key,table⟩ :: cache.filter (fun entry => decide (entry.1≠key))

def MarkedTowerWCacheModels (cache : MarkedTowerWCache) : Prop :=
  (cache.map Sigma.fst).Nodup ∧ ∀ entry∈cache,
    entry.2=markedTowerNativeWProduction entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2

public theorem fr499_cache_empty : MarkedTowerWCacheModels [] :=
  ⟨List.nodup_nil,fun _ member => by cases member⟩

public theorem fr499_cache_find (key : MarkedTowerWCacheKey) (cache : MarkedTowerWCache)
    (models : MarkedTowerWCacheModels cache)
    (table : FiniteWeightedTable (Fin key.2.2.2 → Nat)) (found : markedTowerWCacheFind key cache=some table) :
    table=markedTowerNativeWProduction key.1 key.2.1 key.2.2.1 key.2.2.2 := by
  induction cache with
  | nil => cases found
  | cons entry rest ih =>
    rw [markedTowerWCacheFind] at found
    split at found
    · rename_i same
      cases same
      have sameTable := Option.some.inj found
      exact sameTable.symm.trans (models.2 entry List.mem_cons_self)
    · exact ih ⟨(List.nodup_cons.mp models.1).2,fun e member => models.2 e (List.mem_cons_of_mem _ member)⟩ found

public theorem fr499_cache_store_models (key : MarkedTowerWCacheKey) (cache : MarkedTowerWCache)
    (models : MarkedTowerWCacheModels cache) (table : FiniteWeightedTable (Fin key.2.2.2 → Nat))
    (correct : table=markedTowerNativeWProduction key.1 key.2.1 key.2.2.1 key.2.2.2) :
    MarkedTowerWCacheModels (markedTowerWCacheStore key table cache) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨entry,filtered,same⟩ := List.mem_map.mp member
      exact (of_decide_eq_true (List.mem_filter.mp filtered).2) same
    · exact models.1.sublist (List.filter_sublist.map Sigma.fst)
  · intro entry member
    rcases List.mem_cons.mp member with same | old
    · subst entry; exact correct
    · exact models.2 entry (List.mem_filter.mp old).1

public theorem fr499_cache_store_find (key : MarkedTowerWCacheKey)
    (table : FiniteWeightedTable (Fin key.2.2.2 → Nat)) (cache : MarkedTowerWCache) :
    markedTowerWCacheFind key (markedTowerWCacheStore key table cache)=some table := by
  simp [markedTowerWCacheStore,markedTowerWCacheFind]

public theorem fr499_cache_store_keeps (key : MarkedTowerWCacheKey)
    (table : FiniteWeightedTable (Fin key.2.2.2 → Nat)) (cache : MarkedTowerWCache)
    (absent : markedTowerWCacheFind key cache=none) :
    cache ⊆ markedTowerWCacheStore key table cache := by
  have noKey : ∀ entry∈cache,entry.1≠key := by
    induction cache with
    | nil => intro entry member; cases member
    | cons first rest ih =>
      rw [markedTowerWCacheFind] at absent
      split at absent
      · cases absent
      · rename_i different
        intro entry member
        rcases List.mem_cons.mp member with same | old
        · subst entry; exact different
        · exact ih absent entry old
  intro entry member
  exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨member,decide_eq_true (noKey entry member)⟩)

public def fr499_Spec {A : Type} (run : MarkedTowerWCache → A×MarkedTowerWCache) (value : A) : Prop :=
  ∀ cache,MarkedTowerWCacheModels cache →
    (run cache).1=value ∧ MarkedTowerWCacheModels (run cache).2 ∧ cache ⊆ (run cache).2

public def fr499_pure {A : Type} (value : A) (cache : MarkedTowerWCache) : A×MarkedTowerWCache := (value,cache)
public def fr499_bind {A B : Type} (run : MarkedTowerWCache → A×MarkedTowerWCache)
    (next : A → MarkedTowerWCache → B×MarkedTowerWCache) (cache : MarkedTowerWCache) : B×MarkedTowerWCache :=
  let first := run cache
  next first.1 first.2

public theorem fr499_pure_spec {A : Type} (value : A) : fr499_Spec (fr499_pure value) value :=
  fun cache models => ⟨rfl,models,fun _ member => member⟩

public theorem fr499_bind_spec {A B : Type} (run : MarkedTowerWCache → A×MarkedTowerWCache)
    (next : A → MarkedTowerWCache → B×MarkedTowerWCache) (value : A) (answer : B)
    (first : fr499_Spec run value) (second : fr499_Spec (next value) answer) :
    fr499_Spec (fr499_bind run next) answer := by
  intro cache models
  have before := first cache models
  have later := second (run cache).2 before.2.1
  simp only [fr499_bind,before.1]
  exact ⟨later.1,later.2.1,fun e member => later.2.2 (before.2.2 member)⟩

public def fr499_flatMap {I A : Type} (branch : I → MarkedTowerWCache → List A×MarkedTowerWCache) :
    List I → MarkedTowerWCache → List A×MarkedTowerWCache
  | [],cache => ([],cache)
  | i::rest,cache =>
    let first := branch i cache
    let later := fr499_flatMap branch rest first.2
    (first.1++later.1,later.2)

public theorem fr499_flatMap_spec {I A : Type} (branch : I → MarkedTowerWCache → List A×MarkedTowerWCache)
    (rows : List I) (pure : I → List A)
    (correct : ∀ i∈rows,fr499_Spec (branch i) (pure i)) :
    fr499_Spec (fr499_flatMap branch rows) (rows.flatMap pure) := by
  induction rows with
  | nil => exact fr499_pure_spec []
  | cons i rest ih =>
    intro cache models
    have first := correct i List.mem_cons_self cache models
    have later := ih (fun j member => correct j (List.mem_cons_of_mem _ member)) _ first.2.1
    exact ⟨by change (branch i cache).1++_= _; rw [first.1,later.1]; rfl,
      later.2.1,fun e member => later.2.2 (first.2.2 member)⟩

noncomputable def markedTowerNativeChildOptionsFromTable (row : MarkedTowerNumericChildRow)
    (free proper depth : Nat) (input : Nat×Bool)
    (table : FiniteWeightedTable (Fin (depth+1) → Nat)) : FiniteWeightedTable (Fin depth → Nat) :=
  let labelFactor := Binomial free (row.1-row.2.1)*Binomial proper row.2.1*
    (if row.2.2 then row.2.1 else 1)
  if labelFactor=0 then [] else
    table.flatMap (fun entry =>
      let inherited := markedTowerFullExitSignaturePrefix depth entry.1
      if (0<inherited ↔ input.2=true) then
        let lift := standaloneSelfcoreLift input.1 inherited (entry.1 (Fin.last depth))
        if lift=0 then [] else [(fun j => entry.1 j.castSucc,(labelFactor : Int)*entry.2*lift)]
      else [])

noncomputable def markedTowerNativeWMItemFromChildren
    (size marks : Nat) (em : Bool) (sigma sing depth : Nat)
    (entry : MarkedTowerNativeMKey × Int) (combs : FiniteWeightedTable (Fin depth → Nat)) : FiniteWeightedTable (Fin depth → Nat) :=
  if combs=[] then [] else
    (markedTowerNativeHardHistogramEntries entry.1.1 depth).flatMap (fun h =>
      let base := (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)*entry.2*h.2
      if base=0 then [] else weightedTableScale base (markedTowerHistogramShift depth h.1 combs))

abbrev MarkedTowerWCachedQuery := (size marks : Nat) → Bool → (depth : Nat) →
  MarkedTowerWCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerWCache

public def fr499_QueryModels (parent : Nat) (query : MarkedTowerWCachedQuery) : Prop :=
  ∀ child,child<parent → ∀ marks em depth,
    fr499_Spec (query child marks em depth) (markedTowerNativeWProduction child marks em depth)

/-- Literal ordered child recursion. The W call precedes BOTH the empty-subtable
    and label-factor skips, and its cache is retained even when no item survives. -/
noncomputable def markedTowerWCachedChildrenRec (query : MarkedTowerWCachedQuery) (depth : Nat) :
    List (Nat×Bool) → Nat → Nat → Nat → (Fin depth → Nat) → Int → MarkedTowerWCache →
      FiniteWeightedTable (Fin depth → Nat)×MarkedTowerWCache
  | [],size,proper,_,acc,weight,cache => (if size=0 ∧ proper=0 then [(acc,weight)] else [],cache)
  | input::inputs,size,proper,free,acc,weight,cache =>
    fr499_flatMap (fun childSize =>
      fr499_flatMap (fun childMarks =>
        fr499_flatMap (fun childEntry =>
          fr499_bind (query childSize childMarks childEntry (depth+1)) (fun sub =>
            fr499_flatMap (fun entry =>
              markedTowerWCachedChildrenRec query depth inputs (size-childSize) (proper-childMarks)
                (free-(childSize-childMarks)) (fun j => acc j+entry.1 j) (weight*entry.2))
              (markedTowerNativeChildOptionsFromTable (childSize,childMarks,childEntry) free proper depth input sub)))
          boolListing.elements)
        (List.range' 1 (min proper childSize)))
      (List.range' 2 (size-1)) cache

public theorem fr499_children_spec (query : MarkedTowerWCachedQuery) (parent depth : Nat)
    (callback : fr499_QueryModels parent query) (inputs : List (Nat×Bool))
    (remaining proper free : Nat) (small : remaining<parent) (acc : Fin depth → Nat) (weight : Int) :
    fr499_Spec (markedTowerWCachedChildrenRec query depth inputs remaining proper free acc weight)
      (markedTowerNativeChildrenRecWith markedTowerNativeWProduction depth inputs remaining proper free acc weight) := by
  induction inputs generalizing remaining proper free acc weight with
  | nil => exact fr499_pure_spec _
  | cons input inputs ih =>
    simp only [markedTowerWCachedChildrenRec,markedTowerNativeChildrenRecWith]
    apply fr499_flatMap_spec
    intro childSize member
    have smaller := marked_tower_native_ENTIRE_traversed_child_physical_size_smaller parent remaining childSize small member
    apply fr499_flatMap_spec
    intro childMarks _
    apply fr499_flatMap_spec
    intro childEntry _
    apply fr499_bind_spec _ _ (markedTowerNativeWProduction childSize childMarks childEntry (depth+1)) _
    · exact callback childSize smaller childMarks childEntry (depth+1)
    · apply fr499_flatMap_spec
      intro entry _
      exact ih _ _ _ (by omega) _ _

noncomputable def markedTowerWCachedChildrenDictionary (query : MarkedTowerWCachedQuery) (depth : Nat)
    (inputs : List (Nat×Bool)) (size proper free : Nat) :
    MarkedTowerWCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerWCache :=
  fr499_bind (markedTowerWCachedChildrenRec query depth inputs size proper free (fun _ => 0) 1)
    (fun entries => fr499_pure (markedTowerHistogramAccumulate entries))

public theorem fr499_children_dictionary_spec (query : MarkedTowerWCachedQuery) (parent depth : Nat)
    (callback : fr499_QueryModels parent query) (inputs : List (Nat×Bool))
    (remaining proper free : Nat) (small : remaining<parent) :
    fr499_Spec (markedTowerWCachedChildrenDictionary query depth inputs remaining proper free)
      (markedTowerNativeChildrenDictionaryWith markedTowerNativeWProduction depth inputs remaining proper free) := by
  apply fr499_bind_spec _ _
    (markedTowerNativeChildrenRecWith markedTowerNativeWProduction depth inputs remaining proper free (fun _ => 0) 1) _
  · exact fr499_children_spec query parent depth callback inputs remaining proper free small _ _
  · exact fr499_pure_spec _

noncomputable def markedTowerWCachedMItem (query : MarkedTowerWCachedQuery)
    (size marks : Nat) (em : Bool) (sigma sing depth : Nat) (entry : MarkedTowerNativeMKey×Int) :
    MarkedTowerWCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerWCache :=
  fr499_bind (markedTowerWCachedChildrenDictionary query depth entry.1.2
    (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))))
    (fun combs => fr499_pure (markedTowerNativeWMItemFromChildren size marks em sigma sing depth entry combs))

public theorem fr499_item_spec (query : MarkedTowerWCachedQuery)
    (size marks : Nat) (em : Bool) (positive : 0<size) (callback : fr499_QueryModels size query)
    (sigma sing depth : Nat) (entry : MarkedTowerNativeMKey×Int) :
    fr499_Spec (markedTowerWCachedMItem query size marks em sigma sing depth entry)
      (markedTowerNativeWMItemEntriesWith markedTowerNativeWProduction size marks em sigma sing depth entry) := by
  apply fr499_bind_spec _ _
    (markedTowerNativeChildrenDictionaryWith markedTowerNativeWProduction depth entry.1.2
      (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))) _
  · exact fr499_children_dictionary_spec query size depth callback entry.1.2 _ _ _ (by omega)
  · exact fr499_pure_spec _

noncomputable def markedTowerWCachedTmp (query : MarkedTowerWCachedQuery)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerWCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerWCache :=
  if MarkedTowerNativeWGroupRejected size marks em sigma sing j ∨
      markedTowerNumericWParentLabelFactor size marks em sigma sing=0 then fr499_pure [] else
    fr499_bind (fr499_flatMap (markedTowerWCachedMItem query size marks em sigma sing depth)
      (markedTowerNativeMTable (sing+sigma+j+1) sigma j))
      (fun entries => fr499_pure (markedTowerHistogramAccumulate entries))

public theorem fr499_tmp_spec (query : MarkedTowerWCachedQuery)
    (size marks : Nat) (em : Bool) (positive : 0<size) (callback : fr499_QueryModels size query)
    (sigma sing j depth : Nat) :
    fr499_Spec (markedTowerWCachedTmp query size marks em sigma sing j depth)
      (markedTowerNativeWMProductionTmpWith markedTowerNativeWProduction size marks em sigma sing j depth) := by
  unfold markedTowerWCachedTmp markedTowerNativeWMProductionTmpWith
  by_cases skipped : MarkedTowerNativeWGroupRejected size marks em sigma sing j ∨
      markedTowerNumericWParentLabelFactor size marks em sigma sing=0
  · rw [ite_eq_left skipped,ite_eq_left skipped]; exact fr499_pure_spec _
  · rw [ite_eq_right skipped,ite_eq_right skipped]
    apply fr499_bind_spec _ _
      ((markedTowerNativeMTable (sing+sigma+j+1) sigma j).flatMap
        (markedTowerNativeWMItemEntriesWith markedTowerNativeWProduction size marks em sigma sing depth)) _
    · apply fr499_flatMap_spec
      intro entry _
      exact fr499_item_spec query size marks em positive callback sigma sing depth entry
    · exact fr499_pure_spec _

noncomputable def markedTowerWCachedDividedGroup (query : MarkedTowerWCachedQuery)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerWCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerWCache :=
  fr499_bind (markedTowerWCachedTmp query size marks em sigma sing j depth)
    (fun entries => fr499_pure (entries.map (fun entry => (entry.1,entry.2/(Factorial j : Int)))))

public theorem fr499_group_spec (query : MarkedTowerWCachedQuery)
    (size marks : Nat) (em : Bool) (positive : 0<size) (callback : fr499_QueryModels size query)
    (sigma sing j depth : Nat) :
    fr499_Spec (markedTowerWCachedDividedGroup query size marks em sigma sing j depth)
      (markedTowerNativeWMProductionDividedGroupWith markedTowerNativeWProduction size marks em sigma sing j depth) := by
  apply fr499_bind_spec _ _
    (markedTowerNativeWMProductionTmpWith markedTowerNativeWProduction size marks em sigma sing j depth) _
  · exact fr499_tmp_spec query size marks em positive callback sigma sing j depth
  · exact fr499_pure_spec _

/-- The complete cold W body threads the shared cache through sigma/J/sing,
    every M item, all ordered children, and then whole-group division. -/
noncomputable def markedTowerWCachedOut (query : MarkedTowerWCachedQuery)
    (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerWCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerWCache :=
  if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
    fr499_bind (fr499_flatMap (fun sigma =>
      fr499_flatMap (fun j =>
        fr499_flatMap (fun sing => markedTowerWCachedDividedGroup query size marks em sigma sing j depth)
          (List.range size))
        (List.range (marks-bitValue em+1)))
      (List.range (marks-bitValue em+1)))
      (fun entries => fr499_pure (markedTowerHistogramAccumulate entries))
  else fr499_pure []

public theorem fr499_out_spec (query : MarkedTowerWCachedQuery)
    (size marks : Nat) (em : Bool) (depth : Nat) (callback : fr499_QueryModels size query) :
    fr499_Spec (markedTowerWCachedOut query size marks em depth)
      (markedTowerNativeWMProductionOutWith markedTowerNativeWProduction size marks em depth) := by
  unfold markedTowerWCachedOut markedTowerNativeWMProductionOutWith
  by_cases valid : bitValue em≤marks ∧ marks+bitValue (!em)≤size
  · have positive : 0<size := by
      cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at valid <;> omega
    rw [ite_eq_left valid,ite_eq_left valid]
    apply fr499_bind_spec _ _
      ((List.range (marks-bitValue em+1)).flatMap (fun sigma =>
        (List.range (marks-bitValue em+1)).flatMap (fun j =>
          (List.range size).flatMap (fun sing =>
            markedTowerNativeWMProductionDividedGroupWith markedTowerNativeWProduction size marks em sigma sing j depth)))) _
    · apply fr499_flatMap_spec
      intro sigma _
      apply fr499_flatMap_spec
      intro j _
      apply fr499_flatMap_spec
      intro sing _
      exact fr499_group_spec query size marks em positive callback sigma sing j depth
    · exact fr499_pure_spec _
  · rw [ite_eq_right valid,ite_eq_right valid]; exact fr499_pure_spec _

public theorem fr499_cache_store_keeps_models (key : MarkedTowerWCacheKey) (cache : MarkedTowerWCache)
    (models : MarkedTowerWCacheModels cache) (table : FiniteWeightedTable (Fin key.2.2.2 → Nat))
    (correct : table=markedTowerNativeWProduction key.1 key.2.1 key.2.2.1 key.2.2.2) :
    cache ⊆ markedTowerWCacheStore key table cache := by
  intro entry member
  rcases entry with ⟨old,value⟩
  by_cases same : old=key
  · subst old
    have values := (models.2 ⟨key,value⟩ member).trans correct.symm
    change value=table at values
    rw [values]
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨member,decide_eq_true same⟩)

/-- A hit returns the literal stored table and unchanged cache. A miss runs
    all ordered recursive child calls before inserting the parent W key. -/
noncomputable def markedTowerWCachedFuel : Nat → MarkedTowerWCachedQuery
  | 0,size,marks,em,depth,cache => ((markedTowerWCacheFind (size,marks,em,depth) cache).getD [],cache)
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerWCacheFind (size,marks,em,depth) cache with
    | some table => (table,cache)
    | none =>
      let fresh := markedTowerWCachedOut (markedTowerWCachedFuel fuel) size marks em depth cache
      (fresh.1,markedTowerWCacheStore (size,marks,em,depth) fresh.1 fresh.2)

public theorem fr499_cached_fuel_spec (fuel size marks : Nat) (em : Bool) (depth : Nat)
    (enough : size<fuel) :
    fr499_Spec (markedTowerWCachedFuel fuel size marks em depth)
      (markedTowerNativeWProduction size marks em depth) := by
  induction fuel generalizing size marks em depth with
  | zero => omega
  | succ fuel ih =>
    intro cache models
    cases found : markedTowerWCacheFind (size,marks,em,depth) cache with
    | some table =>
      simp only [markedTowerWCachedFuel,found]
      exact ⟨fr499_cache_find _ cache models table found,models,fun _ member => member⟩
    | none =>
      have callback : fr499_QueryModels size (markedTowerWCachedFuel fuel) := by
        intro child smaller childMarks childEntry childDepth
        exact ih child childMarks childEntry childDepth (by omega)
      have fresh := fr499_out_spec (markedTowerWCachedFuel fuel) size marks em depth callback cache models
      have correct := fresh.1.trans (marked_tower_native_ENTIRE_recursive_production_table_equation size marks em depth).symm
      simp only [markedTowerWCachedFuel,found]
      exact ⟨correct,fr499_cache_store_models _ _ fresh.2.1 _ correct,
        fun e member => fr499_cache_store_keeps_models _ _ fresh.2.1 _ correct (fresh.2.2 member)⟩


/-- The physical size supplies termination, while every recursive call shares
    the cache returned by the previous ordered call. -/
noncomputable def markedTowerWCachedSource (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerWCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerWCache :=
  markedTowerWCachedFuel (size+1) size marks em depth

/-- A cache hit returns the exact stored table without any state mutation. -/
theorem marked_tower_native_ENTIRE_cached_fuel_hit
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerWCache)
    (table : FiniteWeightedTable (Fin depth → Nat))
    (found : markedTowerWCacheFind (size,marks,em,depth) cache=some table) :
    markedTowerWCachedFuel fuel size marks em depth cache=(table,cache) := by
  cases fuel <;> simp only [markedTowerWCachedFuel,found,Option.getD_some]

/-- This is the literal cold branch: finish all child calls and the complete
    tmp/division/out traversal, then store this parent key. -/
theorem marked_tower_native_ENTIRE_cached_source_miss
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerWCache)
    (absent : markedTowerWCacheFind (size,marks,em,depth) cache=none) :
    markedTowerWCachedSource size marks em depth cache=
      let fresh := markedTowerWCachedOut (markedTowerWCachedFuel size) size marks em depth cache
      (fresh.1,markedTowerWCacheStore (size,marks,em,depth) fresh.1 fresh.2) := by
  simp only [markedTowerWCachedSource,markedTowerWCachedFuel,absent]

/-- Entire table equality, cache validity and retention of EVERY prior entry
    hold for all physical sizes, marks, return flags and depths. -/
theorem marked_tower_native_ENTIRE_shared_cache_execution
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerWCache)
    (models : MarkedTowerWCacheModels cache) :
    (markedTowerWCachedSource size marks em depth cache).1=
        markedTowerNativeWProduction size marks em depth ∧
      MarkedTowerWCacheModels (markedTowerWCachedSource size marks em depth cache).2 ∧
      cache ⊆ (markedTowerWCachedSource size marks em depth cache).2 :=
  fr499_cached_fuel_spec (size+1) size marks em depth (by omega) cache models

/-- Even invalid or empty-table queries are memoized; no population or
    positive-depth hypothesis is needed for parent insertion. -/
theorem marked_tower_native_ENTIRE_shared_cache_parent_present
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerWCache) :
    markedTowerWCacheFind (size,marks,em,depth)
      (markedTowerWCachedSource size marks em depth cache).2=
        some (markedTowerWCachedSource size marks em depth cache).1 := by
  cases found : markedTowerWCacheFind (size,marks,em,depth) cache with
  | some table =>
    rw [show markedTowerWCachedSource size marks em depth cache=(table,cache) from
      marked_tower_native_ENTIRE_cached_fuel_hit (size+1) size marks em depth cache table found]
    exact found
  | none =>
    rw [marked_tower_native_ENTIRE_cached_source_miss size marks em depth cache found]
    exact fr499_cache_store_find _ _ _

/-- Repeating an actual completed query is a literal hit with no further calls
    and no cache mutation, even without a semantic cache premise. -/
theorem marked_tower_native_ENTIRE_shared_cache_repeat_is_unchanged_hit
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerWCache) :
    let first := markedTowerWCachedSource size marks em depth cache
    markedTowerWCachedSource size marks em depth first.2=(first.1,first.2) :=
  marked_tower_native_ENTIRE_cached_fuel_hit (size+1) size marks em depth _ _
    (marked_tower_native_ENTIRE_shared_cache_parent_present size marks em depth cache)

theorem marked_tower_native_ENTIRE_shared_cache_cold_execution
    (size marks : Nat) (em : Bool) (depth : Nat) :
    (markedTowerWCachedSource size marks em depth []).1=
        markedTowerNativeWProduction size marks em depth ∧
      MarkedTowerWCacheModels (markedTowerWCachedSource size marks em depth []).2 ∧
      markedTowerWCacheFind (size,marks,em,depth)
        (markedTowerWCachedSource size marks em depth []).2=
          some (markedTowerNativeWProduction size marks em depth) := by
  have result := marked_tower_native_ENTIRE_shared_cache_execution size marks em depth [] fr499_cache_empty
  exact ⟨result.1,result.2.1,by
    rw [marked_tower_native_ENTIRE_shared_cache_parent_present,result.1]⟩

public theorem fr499_cache_found_member (key : MarkedTowerWCacheKey) (cache : MarkedTowerWCache)
    (table : FiniteWeightedTable (Fin key.2.2.2 → Nat))
    (found : markedTowerWCacheFind key cache=some table) :
    (⟨key,table⟩ : MarkedTowerWCacheEntry)∈cache := by
  induction cache with
  | nil => cases found
  | cons first rest ih =>
    rw [markedTowerWCacheFind] at found
    split at found
    · rename_i same
      cases same
      have values := Option.some.inj found
      subst table
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih found)

public theorem fr499_cache_key_present (key : MarkedTowerWCacheKey) (cache : MarkedTowerWCache)
    (entry : MarkedTowerWCacheEntry) (member : entry∈cache) (same : entry.1=key) :
    ∃ table,markedTowerWCacheFind key cache=some table := by
  induction cache with
  | nil => cases member
  | cons first rest ih =>
    by_cases hit : first.1=key
    · exact ⟨hit ▸ first.2,by simp only [markedTowerWCacheFind,dite_eq_left hit]⟩
    · rcases List.mem_cons.mp member with equal | old
      · subst entry; exact False.elim (hit same)
      · obtain ⟨table,found⟩ := ih old
        exact ⟨table,by simp only [markedTowerWCacheFind,dite_eq_right hit,found]⟩

public theorem fr499_cache_member_find (key : MarkedTowerWCacheKey) (cache : MarkedTowerWCache)
    (models : MarkedTowerWCacheModels cache)
    (member : (⟨key,markedTowerNativeWProduction key.1 key.2.1 key.2.2.1 key.2.2.2⟩ : MarkedTowerWCacheEntry)∈cache) :
    markedTowerWCacheFind key cache=some (markedTowerNativeWProduction key.1 key.2.1 key.2.2.1 key.2.2.2) := by
  obtain ⟨table,found⟩ := fr499_cache_key_present key cache _ member rfl
  rw [found,fr499_cache_find key cache models table found]

/-- An arbitrary ordered history uses the same shared W slice throughout;
    result entries retain each requested dependent histogram dimension. -/
noncomputable def markedTowerWCachedRequests : List MarkedTowerWCacheKey → MarkedTowerWCache →
    List MarkedTowerWCacheEntry×MarkedTowerWCache
  | [],cache => ([],cache)
  | key::rest,cache =>
    let first := markedTowerWCachedSource key.1 key.2.1 key.2.2.1 key.2.2.2 cache
    let later := markedTowerWCachedRequests rest first.2
    (⟨key,first.1⟩::later.1,later.2)

/-- ALL histories, including repeats, invalid inputs and empty results, return
    their exact production tables, retain old entries and memoize every request. -/
theorem marked_tower_native_ENTIRE_shared_cache_ALL_request_histories
    (keys : List MarkedTowerWCacheKey) (cache : MarkedTowerWCache)
    (models : MarkedTowerWCacheModels cache) :
    (markedTowerWCachedRequests keys cache).1=
        keys.map (fun key => (⟨key,markedTowerNativeWProduction key.1 key.2.1 key.2.2.1 key.2.2.2⟩ : MarkedTowerWCacheEntry)) ∧
      MarkedTowerWCacheModels (markedTowerWCachedRequests keys cache).2 ∧
      cache ⊆ (markedTowerWCachedRequests keys cache).2 ∧
      ∀ key∈keys,markedTowerWCacheFind key (markedTowerWCachedRequests keys cache).2=
        some (markedTowerNativeWProduction key.1 key.2.1 key.2.2.1 key.2.2.2) := by
  induction keys generalizing cache with
  | nil => exact ⟨rfl,models,fun _ member => member,fun _ member => by cases member⟩
  | cons key rest ih =>
    have first := marked_tower_native_ENTIRE_shared_cache_execution key.1 key.2.1 key.2.2.1 key.2.2.2 cache models
    have later := ih (markedTowerWCachedSource key.1 key.2.1 key.2.2.1 key.2.2.2 cache).2 first.2.1
    refine ⟨?_,later.2.1,fun e member => later.2.2.1 (first.2.2 member),?_⟩
    · change (⟨key,_⟩ : MarkedTowerWCacheEntry)::_=_
      rw [first.1,later.1,List.map_cons]
    · intro requested member
      rcases List.mem_cons.mp member with same | old
      · subst requested
        apply fr499_cache_member_find key _ later.2.1
        apply later.2.2.1
        have present := marked_tower_native_ENTIRE_shared_cache_parent_present key.1 key.2.1 key.2.2.1 key.2.2.2 cache
        rw [first.1] at present
        exact fr499_cache_found_member key _ _ present
      · exact later.2.2.2 requested old


public theorem fr499_tmp_equal (first second : MarkedTowerNativeWDictionaryTable)
    (size marks : Nat) (em : Bool) (positive : 0<size) (sigma sing j depth : Nat)
    (agree : ∀ child,child<size → ∀ marks em childDepth,
      first child marks em childDepth=second child marks em childDepth) :
    markedTowerNativeWMProductionTmpWith first size marks em sigma sing j depth=
      markedTowerNativeWMProductionTmpWith second size marks em sigma sing j depth := by
  have item : markedTowerNativeWMItemEntriesWith first size marks em sigma sing depth=
      markedTowerNativeWMItemEntriesWith second size marks em sigma sing depth := by
    funext entry
    have children := fr499_children_equal first second size depth agree entry.1.2
      (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
      (by omega) (fun _ => 0) 1
    simp only [markedTowerNativeWMItemEntriesWith,markedTowerNativeChildrenDictionaryWith,children]
    rfl
  simp only [markedTowerNativeWMProductionTmpWith,item]

/-- The actual state-threaded temporary has a zero whole-group J! remainder,
    while retaining every cache update made by its ordered child calls. -/
theorem marked_tower_native_ENTIRE_shared_cache_tmp_divmod_no_remainder
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (hist : Fin (depth+1) → Nat)
    (sigmaBound : sigma<marks-bitValue em+1) (arityBound : j<marks-bitValue em+1)
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerWCachedTmp (markedTowerWCachedFuel size) size marks em sigma sing j (depth+1) cache
    let v := standaloneCfgDictionaryRead run.1 hist
    v % (Factorial j : Int)=0 ∧
      v / (Factorial j : Int)=
        (markedTowerNumericWDictionaryDynamicNumerator size marks em sigma j sing (depth+1) hist / Factorial j : Nat) ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  dsimp only
  have positive : 0<size := by
    cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at validState <;> omega
  have result := fr499_tmp_spec (markedTowerWCachedFuel size) size marks em positive
    (fun child small childMarks childEntry childDepth =>
      fr499_cached_fuel_spec size child childMarks childEntry childDepth small)
    sigma sing j (depth+1) cache models
  have same := fr499_tmp_equal markedTowerNativeWProduction (markedTowerNativeWProductionFuel size)
    size marks em positive sigma sing j (depth+1) (by
      intro child small childMarks childEntry childDepth
      exact marked_tower_native_ENTIRE_recursive_production_fuel_table_stable
        child size child childMarks childEntry childDepth (Nat.le_refl child) (by omega))
  have division := marked_tower_native_ENTIRE_recursive_production_tmp_divmod_no_remainder
    size size marks em validState (by omega) sigma sing j depth hist sigmaBound arityBound
  exact ⟨by rw [result.1,same]; exact division.1,
    by rw [result.1,same]; exact division.2,result.2.1,result.2.2⟩

/-- Every unbounded histogram query agrees with the protected physical-size
    evaluator, for arbitrary correctly modeled warm or cold caches. -/
theorem marked_tower_native_ENTIRE_shared_cache_physical_size_evaluator
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (hist : Fin depth → Nat) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    standaloneCfgDictionaryRead (markedTowerWCachedSource size marks em depth cache).1 hist=
      (markedTowerNumericWSizeEvaluator size marks em depth hist : Int) := by
  rw [(marked_tower_native_ENTIRE_shared_cache_execution size marks em depth cache models).1]
  exact marked_tower_native_ENTIRE_recursive_production_physical_size_exact size marks em depth positive hist



/-- The ENTIRE independent original mixed-entry graph census equals the actual
    shared-cache W execution. The protected original/SOURCE inverse maps are
    the same maps used in the recursive-production census. -/
theorem marked_tower_original_ENTIRE_mixed_entry_shared_cache_W_census
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) (cache : MarkedTowerWCache)
    (models : MarkedTowerWCacheModels cache) :
    let run : FiniteWeightedTable (Fin (depth+1) → Nat)×MarkedTowerWCache :=
      markedTowerWCachedSource vertices.elements.length
      (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) cache
    (finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩ : Int)=
      standaloneCfgDictionaryRead run.1 hist ∧
    MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  dsimp only
  generalize execution : markedTowerWCachedSource vertices.elements.length
    (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) cache=result
  have correct := marked_tower_native_ENTIRE_shared_cache_execution vertices.elements.length
    (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) cache models
  rw [execution] at correct
  have previous := marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_recursive_production_W
    vertices entry marks depth hist
  refine ⟨?_,correct.2.1,correct.2.2⟩
  · exact previous.2.2.2.2.trans (congrArg (fun table => standaloneCfgDictionaryRead table hist) correct.1.symm)


end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

/-- The genuine no-return root key has no child return shots and zero return
    in-degree. Its degrees retain the supplied child order. -/
def markedTowerRootDegreeFULLKey {parentSize children : Nat}
    (degrees : Fin children → Fin (parentSize+1)) :
    LevelChildDegreeWord parentSize children × Fin (parentSize+1) :=
  (fun i => (degrees i,false),⟨0,Nat.zero_lt_succ parentSize⟩)

def MarkedTowerRootFULLKeySupport {parentSize children : Nat}
    (key : LevelChildDegreeWord parentSize children × Fin (parentSize+1)) : Prop :=
  (∀ i,(key.1 i).2=false) ∧ key.2.val=0

def markedTowerRootDegreeFULLKeyLabels (parentSize children : Nat) :
    LabelIso (Fin children → Fin (parentSize+1))
      {key : LevelChildDegreeWord parentSize children × Fin (parentSize+1) //
        MarkedTowerRootFULLKeySupport key} where
  forward degrees := ⟨markedTowerRootDegreeFULLKey degrees,fun _ => rfl,rfl⟩
  backward key := fun i => (key.val.1 i).1
  left_inverse := fun _ => rfl
  right_inverse := by
    intro key
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Prod.ext
      · rfl
      · exact (key.property.1 i).symm
    · exact Fin.ext key.property.2.symm

/-- Actual original no-return graph getters land in the root population,
    without a supplied return flag or grammar condition. -/
theorem marked_tower_root_ENTIRE_actual_original_FULL_key
    {V : Type u} (vertices : FiniteListing V) {h : V} {seeds children : V → Prop}
    (indexing : LabelIso (Fin (selectionSize vertices.elements children)) {v : V // children v})
    (graph : LevelMarkedFlatGraph V h seeds none) :
    levelActualNamedChildInputKey vertices indexing graph=
      markedTowerRootDegreeFULLKey
        (fun i => ((levelActualNamedChildInputKey vertices indexing graph).1 i).1) := by
  apply Prod.ext
  · funext i
    apply Prod.ext
    · rfl
    · simp [levelActualNamedChildInputKey,markedTowerRootDegreeFULLKey,levelActualReturnShot]
  · apply Fin.ext
    rfl

theorem marked_tower_root_ENTIRE_FULL_key_unsupported_zero
    (parentSize marks children : Nat)
    (key : LevelChildDegreeWord parentSize children × Fin (parentSize+1))
    (unsupported : ¬MarkedTowerRootFULLKeySupport key) :
    levelRefinedNativeNamedChildCoefficient parentSize marks children false key.1 key.2.val=0 := by
  by_cases guard : marks+children+bitValue false≤parentSize
  · rw [←level_native_named_child_source_count parentSize marks children false guard key.1 key.2.val]
    apply cardinality_empty
    intro graph
    apply unsupported
    refine ⟨?_,?_⟩
    · intro i
      have shot := congrArg (fun value : Nat×Bool => value.2) (graph.property.1 i)
      simpa [levelActualReturnShot,levelNumericInputReturn] using shot.symm
    · have returned := graph.property.2
      simpa [levelActualReturnInDegree,levelNumericInputReturn] using returned.symm
  · exact level_refined_native_named_child_invalid parentSize marks children false _ _ guard

/-- Unsupported FULL keys contribute zero before any division; the surviving
    finite population is precisely the ordered root degree table. -/
theorem marked_tower_root_ENTIRE_FULL_key_weighted_R_table
    (vertices children marks : Nat) (nonempty : vertices≠0)
    (weight : LevelChildDegreeWord (vertices-1) children × Fin (vertices-1+1) → Nat) :
    ((levelReturnNativeNamedKeyListing (vertices-1) children).elements.map (fun key =>
      levelRefinedNativeNamedChildCoefficient (vertices-1) marks children false key.1 key.2.val * weight key)).sum=
      ((levelRootNativeTable vertices children marks).map (fun entry =>
        entry.2*weight (markedTowerRootDegreeFULLKey entry.1))).sum := by
  let keys := levelReturnNativeNamedKeyListing (vertices-1) children
  let value := fun key : LevelChildDegreeWord (vertices-1) children × Fin (vertices-1+1) =>
    levelRefinedNativeNamedChildCoefficient (vertices-1) marks children false key.1 key.2.val*weight key
  have zero : ∀ key,¬MarkedTowerRootFULLKeySupport key → value key=0 := by
    intro key absent
    dsimp only [value]
    rw [marked_tower_root_ENTIRE_FULL_key_unsupported_zero _ _ _ key absent,Nat.zero_mul]
  have filtered := weighted_subtype_sum keys MarkedTowerRootFULLKeySupport value
  have same : (keys.elements.map (fun key => if MarkedTowerRootFULLKeySupport key then value key else 0)).sum=
      (keys.elements.map value).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro key _
    by_cases supported : MarkedTowerRootFULLKeySupport key
    · rw [ite_eq_left supported]
    · rw [ite_eq_right supported,zero key supported]
  have relabel := weighted_sum_relabel
    (levelRootNativeDegreeWordListing vertices children)
    (subtypeListing keys MarkedTowerRootFULLKeySupport)
    (markedTowerRootDegreeFULLKeyLabels (vertices-1) children)
    (fun degrees => levelRootNativeTableCoefficient vertices children marks degrees*
      weight (markedTowerRootDegreeFULLKey degrees))
    (fun key => value key.val) (by
      intro degrees
      simp only [value,markedTowerRootDegreeFULLKeyLabels,markedTowerRootDegreeFULLKey,
        levelRootNativeTableCoefficient,ite_eq_right nonempty])
  exact (filtered.trans same).symm.trans (relabel.symm.trans (by
    simp only [levelRootNativeTable,List.map_map,Function.comp_def]))

theorem marked_tower_root_ENTIRE_sparse_R_weighted_table
    (vertices children marks : Nat)
    (weight : (Fin children → Fin (vertices-1+1)) → Nat) :
    ((levelRootNativeSparseTable vertices children marks).map (fun entry => entry.2*weight entry.1)).sum=
      ((levelRootNativeTable vertices children marks).map (fun entry => entry.2*weight entry.1)).sum := by
  unfold levelRootNativeSparseTable
  rw [filtered_weighted_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  by_cases zero : entry.2=0 <;> simp [zero]

variable {C : Type u}

public theorem fr500_nat_scale_toNat (n : Nat) (z : Int) : ((n : Int)*z).toNat=n*z.toNat := by
  cases z with
  | ofNat k =>
    change ((n : Int)*(k : Int)).toNat=n*k
    rw [←Int.natCast_mul,Int.toNat_natCast]
  | negSucc k =>
    change ((n : Int)*(-(k+1 : Nat) : Int)).toNat=n*0
    rw [Int.mul_neg,←Int.natCast_mul,Int.toNat_neg_natCast,Nat.mul_zero]

noncomputable def markedTowerFiniteRootRKeyNumerator (fuel : Nat) (vertices : FiniteListing C)
    (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) : Nat :=
  ((levelRootNativeSparseTable frame.vertices.elements.length
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))
    (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))).map (fun entry =>
      entry.2 * ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
        (markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing
          (markedTowerRootDegreeFULLKey entry.1)).toNat)).sum)).sum

theorem marked_tower_finite_root_ENTIRE_R_numerator_ALL_key_indexing
    (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :
    markedTowerFiniteRootRKeyNumerator fuel vertices frame marks=
      markedTowerFiniteRootALLKeyIndexingCensus fuel vertices marks frame := by
  have nonempty : frame.vertices.elements.length≠0 := by
    have positive := finite_listing_positive frame.vertices frame.root
    omega
  unfold markedTowerFiniteRootRKeyNumerator
  rw [marked_tower_root_ENTIRE_sparse_R_weighted_table _ _ _
    (fun degrees => ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
      (markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing
        (markedTowerRootDegreeFULLKey degrees)).toNat)).sum)]
  rw [←marked_tower_root_ENTIRE_FULL_key_weighted_R_table _ _ _ nonempty
    (fun key => ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
      (markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing key).toNat)).sum)]
  unfold markedTowerFiniteRootALLKeyIndexingCensus
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [←sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro indexing _
  have root := marked_tower_finite_root_ENTIRE_recursive_FULL_key_native_scalar_census
    fuel vertices frame marks (frame.entry frame.root) rfl indexing key
  have returned := marked_tower_finite_returned_ENTIRE_recursive_FULL_key_native_profile_scalar_census
    fuel vertices frame marks none (frame.entry frame.root) rfl indexing key
    (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)
  have same := (congrArg Int.toNat root.symm).trans (congrArg Int.toNat returned)
  rw [fr500_nat_scale_toNat] at same
  exact same

/-- The whole group is an exact J! multiple, with every original compatible
    recursive child and covered source choice still in the population. -/
theorem marked_tower_finite_root_ENTIRE_R_numerator_exact_child_naming_multiplicity
    (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :
    markedTowerFiniteRootRKeyNumerator fuel vertices frame marks=
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame
        (frame.entry frame.root) marks none⟩ *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) := by
  rw [marked_tower_finite_root_ENTIRE_R_numerator_ALL_key_indexing]
  exact marked_tower_finite_root_ENTIRE_ALL_key_indexing_before_J_division fuel vertices frame marks

theorem marked_tower_finite_root_ENTIRE_R_numerator_divmod
    (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :
    let acc := markedTowerFiniteRootRKeyNumerator fuel vertices frame marks
    let fJ := Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))
    acc % fJ=0 ∧ acc / fJ=
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame
        (frame.entry frame.root) marks none⟩ := by
  dsimp only
  rw [marked_tower_finite_root_ENTIRE_R_numerator_exact_child_naming_multiplicity]
  exact ⟨Nat.mul_mod_left _ _,Nat.mul_div_cancel _ (factorial_positive _)⟩

noncomputable def markedTowerFiniteRootRNumericProfileCensus
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) : Nat :=
  let frame := markedTowerFiniteRootNumericProfileReferenceFrame vertices header marks profile
  (markedTowerPhysicalSlotAllocationFactor vertices frame marks *
    markedTowerFiniteRootRKeyNumerator fuel vertices frame marks) /
    (markedTowerPhysicalProfileNamingFactor vertices frame marks *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))

theorem marked_tower_finite_root_ENTIRE_R_numeric_profile_census
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) :
    markedTowerFiniteRootRNumericProfileCensus fuel vertices header marks profile=
      markedTowerFiniteRootNumericProfileCensus fuel vertices header marks profile := by
  unfold markedTowerFiniteRootRNumericProfileCensus markedTowerFiniteRootNumericProfileCensus
  dsimp only
  rw [marked_tower_finite_root_ENTIRE_R_numerator_ALL_key_indexing]

/-- The ENTIRE original graph population, not a finite prefix, is counted by
    degree-only R rows and the genuine independent child/source scalar sum.
    Both physical profile naming and J! divisions are retained. -/
theorem marked_tower_original_ENTIRE_root_graph_ALL_profiles_R_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      ((markedTowerFiniteRootNumericProfilesListing vertices header marks).elements.map
        (markedTowerFiniteRootRNumericProfileCensus (2*vertices.elements.length) vertices header marks)).sum := by
  rw [marked_tower_ENTIRE_original_root_graph_ALL_numeric_profiles_both_naming_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (marked_tower_finite_root_ENTIRE_R_numeric_profile_census _ _ _ _ profile).symm

public theorem fr500_reference_observation (size marks : Nat) (em : Bool) (depth : Nat)
    (observe : (Fin depth → Nat) → Int) :
    weightedTableObservation (markedTowerNativeWReference size marks em depth) observe=
      ((markedTowerNumericWFullSignatureBox size depth).elements.map (fun boxed =>
        (markedTowerNumericWSizeEvaluator size marks em depth (fun i => (boxed i).val) : Int)*
          observe (fun i => (boxed i).val))).sum := by
  unfold markedTowerNativeWReference weightedTableObservation
  rw [List.map_map]
  unfold markedTowerNumericWSparseTable
  rw [filtered_weighted_sum_integer]
  have remove : ∀ entry : (Fin depth → Nat)×Nat,
      (if entry.2≠0 then (entry.2 : Int)*observe entry.1 else 0)=
        (entry.2 : Int)*observe entry.1 := by
    intro entry
    by_cases zero : entry.2=0 <;> simp [zero]
  simp only [Function.comp_def,remove,List.map_map]

/-- Every weighted observation of an actual cached W query, including the
    depth-one root-child lift, agrees with the whole original signature stock.
    The finite signature box is the proved full support, not a prefix control. -/
theorem marked_tower_native_ENTIRE_shared_cache_W_observation
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (observe : (Fin depth → Nat) → Int) (cache : MarkedTowerWCache)
    (models : MarkedTowerWCacheModels cache) :
    weightedTableObservation (markedTowerWCachedSource size marks em depth cache).1 observe=
      ((markedTowerNumericWFullSignatureBox size depth).elements.map (fun boxed =>
        (markedTowerNumericWSizeEvaluator size marks em depth (fun i => (boxed i).val) : Int)*
          observe (fun i => (boxed i).val))).sum := by
  rw [(marked_tower_native_ENTIRE_shared_cache_execution size marks em depth cache models).1]
  have same : weightedTableObservation (markedTowerNativeWProduction size marks em depth) observe=
      weightedTableObservation (markedTowerNativeWReference size marks em depth) observe := by
    apply weighted_table_lookup_observation_ext
    intro hist
    have unique : ((markedTowerNativeWProduction size marks em depth).map Prod.fst).Nodup :=
      marked_tower_native_ENTIRE_recursive_production_unique size size marks em depth
    rw [←standalone_cfg_dictionary_read_whole_lookup _ unique,
      ←standalone_cfg_dictionary_read_whole_lookup _
        (fr498_reference_unique size marks em depth),
      marked_tower_native_ENTIRE_recursive_production_physical_size_exact size marks em depth positive hist,
      fr498_reference_read size marks em depth hist]
  exact same.trans (fr500_reference_observation size marks em depth observe)

/-- Every actual root-child lift is the all-order original mixed-entry graph
    sum over its physical fresh-column population, read from the shared W cache. -/
theorem marked_tower_original_ENTIRE_root_child_lift_shared_W_census
    {D : Type} (vertices : FiniteListing D) (entry : D) (marks : D → Prop)
    (degree : Nat) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerWCachedSource vertices.elements.length
      (selectionSize vertices.elements marks) (decide (marks entry)) 1 cache
    weightedTableObservation run.1 (fun hist => standaloneSelfcoreLift degree 0 (hist (Fin.last 0)))=
      ((markedTowerNumericWFullSignatureBox vertices.elements.length 1).elements.map (fun boxed =>
        (finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks 0
          (fun i => (boxed i).val)⟩ : Int)*
        standaloneSelfcoreLift degree 0 ((boxed (Fin.last 0)).val))).sum ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  dsimp only
  have result := marked_tower_native_ENTIRE_shared_cache_execution vertices.elements.length
    (selectionSize vertices.elements marks) (decide (marks entry)) 1 cache models
  refine ⟨?_,result.2.1,result.2.2⟩
  rw [marked_tower_native_ENTIRE_shared_cache_W_observation _ _ _ _ (by omega) _ cache models]
  apply congrArg List.sum
  apply List.map_congr_left
  intro boxed _
  have count := marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_W_size_evaluation
    vertices entry marks 0 (fun i => (boxed i).val)
  rw [count.2.2.2.2]

/-- The root has empty inherited histograms. Its ordered children call W at
    depth one and share every intermediate cache, including discarded branches. -/
theorem marked_tower_native_ENTIRE_root_children_shared_W_execution
    (parent remaining proper free : Nat) (small : remaining<parent) (degrees : List Nat)
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerWCachedChildrenDictionary (markedTowerWCachedFuel parent) 0
      (degrees.map (fun t => (t,false))) remaining proper free cache
    run.1=markedTowerNativeChildrenDictionaryWith markedTowerNativeWProduction 0
      (degrees.map (fun t => (t,false))) remaining proper free ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  exact fr499_children_dictionary_spec
    (markedTowerWCachedFuel parent) parent 0
    (fun child bound childMarks childEntry childDepth =>
      fr499_cached_fuel_spec
        parent child childMarks childEntry childDepth bound)
    (degrees.map (fun t => (t,false))) remaining proper free small cache models

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical

/-- The root has no reserved fresh return. Reusing the returned row data at
    `plain+1` removes exactly that reservation from its conservation equation. -/
abbrev MarkedTowerNumericRootProfileLoop (plain marks : Nat) :=
  MarkedTowerNumericReturnedProfileLoop (plain+1) marks

abbrev MarkedTowerNumericRootProfileSlot {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) :=
  Option (Sum (Fin loop.sing) (Sum (Fin loop.sigma) (Fin loop.children.length)))

noncomputable def markedTowerNumericRootProfileSlotListing {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) :
    FiniteListing (MarkedTowerNumericRootProfileSlot loop) :=
  optionListing (sumListing (finListing loop.sing)
    (sumListing (finListing loop.sigma) (finListing loop.children.length)))

def markedTowerNumericRootProfileSlotToReturned {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) :
    MarkedTowerNumericRootProfileSlot loop → MarkedTowerNumericReturnedProfileSlot loop
  | none => none
  | some q => some (some q)

def markedTowerNumericRootProfileCount {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (color : Bool)
    (q : MarkedTowerNumericRootProfileSlot loop) : Nat :=
  markedTowerNumericReturnedProfileCount loop color (markedTowerNumericRootProfileSlotToReturned loop q)

def markedTowerNumericRootProfileEntryColor {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool)
    (q : MarkedTowerNumericRootProfileSlot loop) : Bool :=
  markedTowerNumericReturnedProfileEntryColor loop rootColor (markedTowerNumericRootProfileSlotToReturned loop q)

public theorem fr501_option_elements {A : Type} (listing : FiniteListing A) :
    (optionListing listing).elements=none::listing.elements.map some := by
  change uniqueList (none::listing.elements.map some)=_
  apply uniqueList_eq_of_nodup
  refine List.nodup_cons.mpr ⟨?_,?_⟩
  · intro included
    obtain ⟨a,_,same⟩ := List.mem_map.mp included
    cases same
  · exact nodup_map_on listing.nodup (fun _ _ _ _ same => Option.some.inj same)

public theorem fr501_ordinal_map {A B : Type} (rows : List A) (read : A → B) :
    ((finListing rows.length).elements.map (fun i => read (rows[i.val]'i.isLt)))=rows.map read := by
  apply List.ext_getElem
  · simp only [List.length_map,fin_listing_length]
  · intro k first second
    simp only [finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast]

/-- Exact root color budgets, with no extra ordinary singleton. -/
theorem marked_tower_numeric_root_ENTIRE_requested_color_totals {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (color : Bool) :
    ((markedTowerNumericRootProfileSlotListing loop).elements.map
      (markedTowerNumericRootProfileCount loop color)).sum=if color then marks else plain := by
  unfold markedTowerNumericRootProfileSlotListing
  simp only [fr501_option_elements,sumListing,List.map_cons,List.map_append,List.map_map,
    List.sum_cons,List.sum_append,markedTowerNumericRootProfileCount,
    markedTowerNumericRootProfileSlotToReturned,markedTowerNumericReturnedProfileCount,
    Nat.zero_add,Function.comp_def]
  cases color
  · simp only [Bool.false_eq_true,ite_false]
    rw [sum_map_constant,sum_map_constant,fin_listing_length,fin_listing_length]
    simp only [Nat.mul_one,Nat.mul_zero]
    unfold markedTowerNumericReturnedProfileRow
    rw [fr501_ordinal_map loop.children (fun row : MarkedTowerNumericChildRow => row.1-row.2.1)]
    have total := loop.plainTotal
    omega
  · simp only [ite_true]
    rw [sum_map_constant,sum_map_constant,fin_listing_length,fin_listing_length]
    simp only [Nat.mul_one,Nat.mul_zero,Nat.zero_add]
    unfold markedTowerNumericReturnedProfileRow
    rw [fr501_ordinal_map loop.children (fun row : MarkedTowerNumericChildRow => row.2.1)]
    exact loop.markTotal

section RootPhysicalRealization
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
variable (loop : MarkedTowerNumericRootProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

noncomputable def markedTowerNumericRootOrdinaryOwner (color : Bool) :
    {a : C // a≠header ∧ decide (marks a)=color} → MarkedTowerNumericRootProfileSlot loop :=
  colorPopulationOrderedAssignment (markedTowerNumericProperColorPool vertices header marks color)
    (markedTowerNumericRootProfileSlotListing loop) (markedTowerNumericRootProfileCount loop color) (by
      rw [marked_tower_numeric_root_ENTIRE_requested_color_totals]
      cases color <;> rfl)

noncomputable def markedTowerNumericRootPhysicalOwner (a : C) : MarkedTowerNumericRootProfileSlot loop :=
  if first : a=header then none else
    markedTowerNumericRootOrdinaryOwner vertices header marks loop (decide (marks a)) ⟨a,first,rfl⟩

theorem marked_tower_numeric_root_ENTIRE_physical_owner_ordinary
    (color : Bool) (a : {a : C // a≠header ∧ decide (marks a)=color}) :
    markedTowerNumericRootPhysicalOwner vertices header marks loop a.val=
      markedTowerNumericRootOrdinaryOwner vertices header marks loop color a := by
  obtain ⟨a,proper,tag⟩ := a
  cases tag
  simp only [markedTowerNumericRootPhysicalOwner,dite_eq_right proper]

theorem marked_tower_numeric_root_ENTIRE_proper_physical_populations
    (color : Bool) (q : MarkedTowerNumericRootProfileSlot loop) :
    selectionSize vertices.elements (fun a => a≠header ∧ decide (marks a)=color ∧
      markedTowerNumericRootPhysicalOwner vertices header marks loop a=q)=
      markedTowerNumericRootProfileCount loop color q := by
  let first := tagFiberListing (markedTowerNumericProperColorPool vertices header marks color)
    (markedTowerNumericRootOrdinaryOwner vertices header marks loop color) q
  let second := subtypeListing vertices (fun a => a≠header ∧ decide (marks a)=color ∧
    markedTowerNumericRootPhysicalOwner vertices header marks loop a=q)
  let labels : LabelIso {a : {a : C // a≠header ∧ decide (marks a)=color} //
      markedTowerNumericRootOrdinaryOwner vertices header marks loop color a=q}
      {a : C // a≠header ∧ decide (marks a)=color ∧
        markedTowerNumericRootPhysicalOwner vertices header marks loop a=q} := {
    forward := fun a => ⟨a.val.val,a.val.property.1,a.val.property.2,
      (marked_tower_numeric_root_ENTIRE_physical_owner_ordinary vertices header marks loop color a.val).trans a.property⟩
    backward := fun a => ⟨⟨a.val,a.property.1,a.property.2.1⟩,
      (marked_tower_numeric_root_ENTIRE_physical_owner_ordinary vertices header marks loop color
        ⟨a.val,a.property.1,a.property.2.1⟩).symm.trans a.property.2.2⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  have same := bijection_listing_length first second labels.forward labels.backward labels.left_inverse labels.right_inverse
  have count := color_population_ordered_assignment_fiber
    (markedTowerNumericProperColorPool vertices header marks color)
    (markedTowerNumericRootProfileSlotListing loop) (markedTowerNumericRootProfileCount loop color) (by
      rw [marked_tower_numeric_root_ENTIRE_requested_color_totals]
      cases color <;> rfl) q
  exact (selection_size_listing vertices _).symm.trans (same.symm.trans count)

theorem marked_tower_numeric_root_ENTIRE_physical_owner_header :
    markedTowerNumericRootPhysicalOwner vertices header marks loop header=none := by
  simp [markedTowerNumericRootPhysicalOwner]

theorem marked_tower_numeric_root_ENTIRE_reserved_owner_fiber (a : C) :
    markedTowerNumericRootPhysicalOwner vertices header marks loop a=none ↔ a=header := by
  by_cases root : a=header
  · subst a
    simp only [marked_tower_numeric_root_ENTIRE_physical_owner_header]
  · constructor
    · intro same
      have zero := marked_tower_numeric_root_ENTIRE_proper_physical_populations vertices header marks loop
        (decide (marks a)) none
      change selectionSize vertices.elements _=0 at zero
      exact (selection_size_zero_no_member zero (vertices.complete a) ⟨root,rfl,same⟩).elim
    · exact fun same => (root same).elim

theorem marked_tower_numeric_root_ENTIRE_physical_entries_exist
    (q : MarkedTowerNumericRootProfileSlot loop) :
    ∃ a : C,markedTowerNumericRootPhysicalOwner vertices header marks loop a=q ∧
      decide (marks a)=markedTowerNumericRootProfileEntryColor loop (decide (marks header)) q := by
  by_cases root : q=none
  · subst q
    exact ⟨header,marked_tower_numeric_root_ENTIRE_physical_owner_header vertices header marks loop,rfl⟩
  let color := markedTowerNumericRootProfileEntryColor loop (decide (marks header)) q
  have count := marked_tower_numeric_root_ENTIRE_proper_physical_populations vertices header marks loop color q
  have positive : 0<markedTowerNumericRootProfileCount loop color q := by
    apply marked_tower_numeric_returned_ENTIRE_requested_entry_color_positive loop (decide (marks header))
    · cases q <;> simp [markedTowerNumericRootProfileSlotToReturned] at root ⊢
    · cases q <;> simp [markedTowerNumericRootProfileSlotToReturned]
  rw [←count] at positive
  obtain ⟨a,proper,tag,owner⟩ := (selection_size_positive_iff_exists vertices _).mp positive
  exact ⟨a,owner,tag⟩

noncomputable def markedTowerNumericRootPhysicalEntry (q : MarkedTowerNumericRootProfileSlot loop) : C :=
  Classical.choose (marked_tower_numeric_root_ENTIRE_physical_entries_exist vertices header marks loop q)

theorem marked_tower_numeric_root_ENTIRE_physical_entry_coordinates
    (q : MarkedTowerNumericRootProfileSlot loop) :
    markedTowerNumericRootPhysicalOwner vertices header marks loop
      (markedTowerNumericRootPhysicalEntry vertices header marks loop q)=q ∧
    decide (marks (markedTowerNumericRootPhysicalEntry vertices header marks loop q))=
      markedTowerNumericRootProfileEntryColor loop (decide (marks header)) q :=
  Classical.choose_spec (marked_tower_numeric_root_ENTIRE_physical_entries_exist vertices header marks loop q)

theorem marked_tower_numeric_root_ENTIRE_physical_entry_header :
    markedTowerNumericRootPhysicalEntry vertices header marks loop none=header :=
  (marked_tower_numeric_root_ENTIRE_reserved_owner_fiber vertices header marks loop _).mp
    (marked_tower_numeric_root_ENTIRE_physical_entry_coordinates vertices header marks loop none).1

noncomputable def markedTowerNumericRootEntryOwner : MarkedTowerFiniteEntryOwner C :=
  ⟨fun a => markedTowerNumericRootPhysicalEntry vertices header marks loop
      (markedTowerNumericRootPhysicalOwner vertices header marks loop a),by
    intro a
    exact congrArg (markedTowerNumericRootPhysicalEntry vertices header marks loop)
      (marked_tower_numeric_root_ENTIRE_physical_entry_coordinates vertices header marks loop _).1⟩

noncomputable def markedTowerNumericRootEntrySlotLabels :
    LabelIso (MarkedTowerNumericRootProfileSlot loop)
      (MarkedTowerFiniteEntrySlot (markedTowerNumericRootEntryOwner vertices header marks loop)) where
  forward q := ⟨markedTowerNumericRootPhysicalEntry vertices header marks loop q,
    congrArg (markedTowerNumericRootPhysicalEntry vertices header marks loop)
      (marked_tower_numeric_root_ENTIRE_physical_entry_coordinates vertices header marks loop q).1⟩
  backward a := markedTowerNumericRootPhysicalOwner vertices header marks loop a.val
  left_inverse q := (marked_tower_numeric_root_ENTIRE_physical_entry_coordinates vertices header marks loop q).1
  right_inverse a := Subtype.ext a.property

noncomputable def markedTowerNumericRootEntryShape : MarkedTowerFiniteEntryShape C :=
  ⟨markedTowerNumericRootEntryOwner vertices header marks loop,
    (markedTowerNumericRootEntrySlotLabels vertices header marks loop).forward none,by
      intro a same
      have original : markedTowerNumericRootPhysicalOwner vertices header marks loop a=none := by
        have image := congrArg (markedTowerNumericRootPhysicalOwner vertices header marks loop) same
        exact ((marked_tower_numeric_root_ENTIRE_physical_entry_coordinates vertices header marks loop _).1).symm.trans
          (image.trans (marked_tower_numeric_root_ENTIRE_physical_entry_coordinates vertices header marks loop none).1)
      exact ((marked_tower_numeric_root_ENTIRE_reserved_owner_fiber vertices header marks loop a).mp original).trans
        (marked_tower_numeric_root_ENTIRE_physical_entry_header vertices header marks loop).symm⟩

noncomputable def markedTowerNumericRootNativeShape :
    MarkedTowerFiniteNativeShape vertices header marks none :=
  ⟨markedTowerNumericRootEntryShape vertices header marks loop,
    marked_tower_numeric_root_ENTIRE_physical_entry_header vertices header marks loop,
    marked_tower_physical_ENTIRE_no_return_slot_colors _ marks⟩

theorem marked_tower_numeric_root_ENTIRE_entry_shape_cell_coordinates
    (a : C) (q : MarkedTowerNumericRootProfileSlot loop) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    frame.owner a=(markedTowerNumericRootEntrySlotLabels vertices header marks loop).forward q ↔
      markedTowerNumericRootPhysicalOwner vertices header marks loop a=q := by
  dsimp only
  change (markedTowerNumericRootEntrySlotLabels vertices header marks loop).forward
    (markedTowerNumericRootPhysicalOwner vertices header marks loop a)=_ ↔ _
  exact ⟨label_iso_injective _,congrArg _⟩

public theorem fr501_nested_fiber_length {Q : Type} (P : C → Prop) (tag : C → Q) (q : Q) :
    (tagFiberListing (subtypeListing vertices P) (fun a => tag a.val) q).elements.length=
      selectionSize vertices.elements (fun a => P a ∧ tag a=q) := by
  let labels : LabelIso {a : {a : C // P a} // tag a.val=q} {a : C // P a ∧ tag a=q} := {
    forward := fun a => ⟨a.val.val,a.val.property,a.property⟩
    backward := fun a => ⟨⟨a.val,a.property.1⟩,a.property.2⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact (bijection_listing_length _ (subtypeListing vertices (fun a => P a ∧ tag a=q))
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans (selection_size_listing vertices _)

theorem marked_tower_numeric_root_ENTIRE_entry_shape_color_populations
    (color : Bool) (q : MarkedTowerNumericRootProfileSlot loop) :
    let shape := markedTowerNumericRootEntryShape vertices header marks loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    (tagFiberListing (markedTowerNumericProperColorPool vertices header marks color) (fun a => frame.owner a.val)
      ((markedTowerNumericRootEntrySlotLabels vertices header marks loop).forward q)).elements.length=
      markedTowerNumericRootProfileCount loop color q := by
  dsimp only
  let shape := markedTowerNumericRootEntryShape vertices header marks loop
  let frame := markedTowerFiniteEntryShapeFrame vertices shape
  let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
  let labels := markedSubtypeLabels
    (LabelIso.identity {a : C // a≠header ∧ decide (marks a)=color})
    (fun a => frame.owner a.val=names.forward q)
    (fun a => markedTowerNumericRootPhysicalOwner vertices header marks loop a.val=q)
    (fun a => (marked_tower_numeric_root_ENTIRE_entry_shape_cell_coordinates vertices header marks loop a.val q).symm)
  have same := bijection_listing_length
    (tagFiberListing (markedTowerNumericProperColorPool vertices header marks color) (fun a => frame.owner a.val) (names.forward q))
    (tagFiberListing (markedTowerNumericProperColorPool vertices header marks color)
      (fun a => markedTowerNumericRootPhysicalOwner vertices header marks loop a.val) q)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have nested := fr501_nested_fiber_length vertices (fun a => a≠header ∧ decide (marks a)=color)
    (markedTowerNumericRootPhysicalOwner vertices header marks loop) q
  have predicates : (fun a : C => (a≠header ∧ decide (marks a)=color) ∧
      markedTowerNumericRootPhysicalOwner vertices header marks loop a=q)=
      (fun a => a≠header ∧ decide (marks a)=color ∧
        markedTowerNumericRootPhysicalOwner vertices header marks loop a=q) := by
    funext a; apply propext
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩
  rw [predicates] at nested
  exact same.trans (nested.trans
    (marked_tower_numeric_root_ENTIRE_proper_physical_populations vertices header marks loop color q))

end RootPhysicalRealization

noncomputable def markedTowerNumericRootArithmeticSlotProfile {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool)
    (q : MarkedTowerNumericRootProfileSlot loop) : Bool×Bool×Nat×Nat :=
  (decide (q=none),markedTowerNumericRootProfileEntryColor loop rootColor q,
    markedTowerNumericRootProfileCount loop false q,markedTowerNumericRootProfileCount loop true q)

noncomputable def markedTowerNumericRootArithmeticProfileHistogram {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool) : MarkedTowerNumericPhysicalProfile :=
  fun profile => (tagFiberListing (markedTowerNumericRootProfileSlotListing loop)
    (markedTowerNumericRootArithmeticSlotProfile loop rootColor) profile).elements.length

section RootArithmeticRealized
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
variable (loop : MarkedTowerNumericRootProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

theorem marked_tower_numeric_root_ENTIRE_native_shape_slot_profile
    (q : MarkedTowerNumericRootProfileSlot loop) :
    let shape := markedTowerNumericRootNativeShape vertices header marks loop
    let slot := (markedTowerNumericRootEntrySlotLabels vertices header marks loop).forward q
    markedTowerFiniteEntryShapeSlotProfile vertices header marks shape.val slot=
      markedTowerNumericRootArithmeticSlotProfile loop (decide (marks header)) q := by
  dsimp only
  let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
  have root : names.forward q=names.forward none ↔ q=none :=
    ⟨label_iso_injective names,congrArg names.forward⟩
  have color := (marked_tower_numeric_root_ENTIRE_physical_entry_coordinates vertices header marks loop q).2
  have plain := marked_tower_numeric_root_ENTIRE_entry_shape_color_populations vertices header marks loop false q
  have marked := marked_tower_numeric_root_ENTIRE_entry_shape_color_populations vertices header marks loop true q
  dsimp only [markedTowerFiniteEntryShapeSlotProfile,markedTowerPhysicalOwnerEntryProfile,
    markedTowerNumericRootArithmeticSlotProfile]
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact root
  · apply Prod.ext
    · exact color
    · apply Prod.ext
      · exact plain
      · exact marked

/-- Every independent root arithmetic word has a genuine owner/entry allocation
    on the physical stock, preserving every slot profile and both label colors. -/
theorem marked_tower_numeric_root_ENTIRE_arithmetic_profile_realized :
    markedTowerFiniteNativeShapeProfileHistogram vertices header marks
      (markedTowerNumericRootNativeShape vertices header marks loop)=
        markedTowerNumericRootArithmeticProfileHistogram loop (decide (marks header)) := by
  funext profile
  let shape := markedTowerNumericRootNativeShape vertices header marks loop
  let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
  let colored : ColoredLabelIso (markedTowerNumericRootArithmeticSlotProfile loop (decide (marks header)))
      (markedTowerFiniteEntryShapeSlotProfile vertices header marks shape.val) :=
    ⟨names,marked_tower_numeric_root_ENTIRE_native_shape_slot_profile vertices header marks loop⟩
  exact (colored_label_fiber_sizes (markedTowerNumericRootProfileSlotListing loop)
    (subtypeListing vertices (fun a => shape.val.fst.val a=a)) _ _ colored profile).symm

noncomputable def markedTowerNumericRootRealizedProfile :
    MarkedTowerFiniteRootNumericProfiles vertices header marks :=
  ⟨markedTowerNumericRootArithmeticProfileHistogram loop (decide (marks header)),
    markedTowerNumericRootNativeShape vertices header marks loop,
    marked_tower_numeric_root_ENTIRE_arithmetic_profile_realized vertices header marks loop⟩

end RootArithmeticRealized

/-- Both maps for the actual root/filler/marked/child strata, with no return slot. -/
noncomputable def markedTowerRootSlotStrataLabels {C : Type}
    (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :
    LabelIso (Option (Sum {q : frame.quotient // MarkedTowerPhysicalUnmarkedOwnSlots frame marks q}
      (Sum {q : frame.quotient // markedTowerPhysicalSingletonSlots frame marks q}
        {q : frame.quotient // markedTowerPhysicalChildSlots frame q}))) frame.quotient := by
  let forward : Option (Sum {q : frame.quotient // MarkedTowerPhysicalUnmarkedOwnSlots frame marks q}
      (Sum {q : frame.quotient // markedTowerPhysicalSingletonSlots frame marks q}
        {q : frame.quotient // markedTowerPhysicalChildSlots frame q})) → frame.quotient
    | none => frame.root
    | some (.inl q) => q.val
    | some (.inr (.inl q)) => q.val
    | some (.inr (.inr q)) => q.val
  let backward (q : frame.quotient) : Option (Sum
      {q : frame.quotient // MarkedTowerPhysicalUnmarkedOwnSlots frame marks q}
      (Sum {q : frame.quotient // markedTowerPhysicalSingletonSlots frame marks q}
        {q : frame.quotient // markedTowerPhysicalChildSlots frame q})) :=
    if atRoot : q=frame.root then none
    else if marked : markedTowerPhysicalSingletonSlots frame marks q then some (.inr (.inl ⟨q,marked⟩))
    else if child : markedTowerPhysicalChildSlots frame q then some (.inr (.inr ⟨q,child⟩))
    else some (.inl ⟨q,atRoot,marked,child⟩)
  refine ⟨forward,backward,?_,?_⟩
  · intro q
    cases q with
    | none => simp only [forward,backward,dite_eq_left]
    | some q =>
      cases q with
      | inl q =>
        simp only [forward,backward,dite_eq_right q.property.1,dite_eq_right q.property.2.1,
          dite_eq_right q.property.2.2]
      | inr q =>
        cases q with
        | inl q => simp only [forward,backward,dite_eq_right q.property.1,dite_eq_left q.property]
        | inr q =>
          have unmarked : ¬markedTowerPhysicalSingletonSlots frame marks q.val := fun marked => marked.2.2 q.property.2
          simp only [forward,backward,dite_eq_right q.property.1,dite_eq_right unmarked,dite_eq_left q.property]
  · intro q
    dsimp only [backward]
    split <;> rename_i first
    · exact first.symm
    · split <;> rename_i second
      · rfl
      · split <;> rfl

section ExtractRootArithmetic
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)

noncomputable def markedTowerPhysicalRootExtractedNumericLoop :
    MarkedTowerNumericRootProfileLoop
      (markedTowerPhysicalLabelPool vertices frame marks false).elements.length
      (markedTowerPhysicalLabelPool vertices frame marks true).elements.length := by
  let sing := selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame marks)
  let sigma := selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks)
  let rows := markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing
  have plain := ((numeric_weak_compositions_mem _ _ _).mp
    (marked_tower_physical_ENTIRE_ordered_color_composition_membership vertices frame marks indexing false)).2
  have marked := ((numeric_weak_compositions_mem _ _ _).mp
    (marked_tower_physical_ENTIRE_ordered_color_composition_membership vertices frame marks indexing true)).2
  simp only [List.sum_cons,marked_tower_physical_ENTIRE_own_plain_color_literal_sing,
    marked_tower_physical_ENTIRE_own_mark_color_literal_sigma,
    marked_tower_physical_ENTIRE_ordered_numeric_child_color_rows,Bool.false_eq_true,ite_false,ite_true] at plain marked
  refine ⟨sing,sigma,rows,?_,marked,marked_tower_physical_ENTIRE_child_integer_profile_guards vertices frame marks indexing⟩
  change sing+(rows.map (fun row => row.1-row.2.1)).sum=_ at plain
  omega

noncomputable def markedTowerPhysicalRootExtractedFillerLabels :
    LabelIso (Fin (markedTowerPhysicalRootExtractedNumericLoop vertices frame marks indexing).sing)
      {q : frame.quotient // MarkedTowerPhysicalUnmarkedOwnSlots frame marks q} :=
  (finLabelIso (subtypeListing_length frame.vertices _)).symm.trans
    (listingLabelIso (subtypeListing frame.vertices _)).symm

noncomputable def markedTowerPhysicalRootExtractedMarkLabels :
    LabelIso (Fin (markedTowerPhysicalRootExtractedNumericLoop vertices frame marks indexing).sigma)
      {q : frame.quotient // markedTowerPhysicalSingletonSlots frame marks q} :=
  (finLabelIso (subtypeListing_length frame.vertices _)).symm.trans
    (listingLabelIso (subtypeListing frame.vertices _)).symm

theorem marked_tower_physical_root_ENTIRE_extracted_child_row_length :
    (markedTowerPhysicalRootExtractedNumericLoop vertices frame marks indexing).children.length=
      selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame) := by
  change (markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing).length=_
  simp only [markedTowerPhysicalOrderedNumericChildRows,List.length_map,fin_listing_length]

noncomputable def markedTowerPhysicalRootExtractedChildLabels :
    LabelIso (Fin (markedTowerPhysicalRootExtractedNumericLoop vertices frame marks indexing).children.length)
      {q : frame.quotient // markedTowerPhysicalChildSlots frame q} :=
  (finLabelIso (marked_tower_physical_root_ENTIRE_extracted_child_row_length vertices frame marks indexing)).trans indexing

noncomputable def markedTowerPhysicalRootExtractedSlotLabels :
    LabelIso (MarkedTowerNumericRootProfileSlot
      (markedTowerPhysicalRootExtractedNumericLoop vertices frame marks indexing)) frame.quotient := by
  let typed := sumLabelIso (markedTowerPhysicalRootExtractedFillerLabels vertices frame marks indexing)
    (sumLabelIso (markedTowerPhysicalRootExtractedMarkLabels vertices frame marks indexing)
      (markedTowerPhysicalRootExtractedChildLabels vertices frame marks indexing))
  exact (selfcoreIndependentOptionStockLabels typed).trans (markedTowerRootSlotStrataLabels frame marks)

theorem marked_tower_physical_root_ENTIRE_extracted_child_row_coordinates
    (i : Fin (markedTowerPhysicalRootExtractedNumericLoop vertices frame marks indexing).children.length) :
    let q := (markedTowerPhysicalRootExtractedChildLabels vertices frame marks indexing).forward i
    let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
    markedTowerNumericReturnedProfileRow
      (markedTowerPhysicalRootExtractedNumericLoop vertices frame marks indexing) i=
      (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q.val))) := by
  dsimp only
  let arity := selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)
  have count := marked_tower_physical_root_ENTIRE_extracted_child_row_length vertices frame marks indexing
  have bounded : i.val<arity := Nat.lt_of_lt_of_eq i.isLt count
  let j := (finLabelIso count).forward i
  let read : Fin arity → MarkedTowerNumericChildRow := fun index =>
    let q := (indexing.forward index).val
    let cell := subtypeListing vertices (fun a => frame.owner a=q)
    (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q)))
  have atIndex : (finListing arity).elements[i.val]'(by rw [fin_listing_length]; exact bounded)=j := by
    apply Fin.ext
    simp only [finListing,List.getElem_finRange,Fin.val_cast]
    rfl
  have mapped : ((finListing arity).elements.map read)[i.val]'(by rw [List.length_map,fin_listing_length]; exact bounded)=
      read ((finListing arity).elements[i.val]'(by rw [fin_listing_length]; exact bounded)) := by
    simp only [List.getElem_map]
  change ((finListing arity).elements.map read)[i.val]'(by rw [List.length_map,fin_listing_length]; exact bounded)=read j
  exact mapped.trans (congrArg read atIndex)

theorem marked_tower_physical_root_ENTIRE_root_profile :
    markedTowerPhysicalSlotProfile vertices frame marks frame.root=
      (true,decide (marks (frame.entry frame.root)),0,0) := by
  change (decide (frame.root=frame.root),_,
    markedTowerPhysicalProperCellColorCount vertices frame marks false frame.root,
    markedTowerPhysicalProperCellColorCount vertices frame marks true frame.root)=_
  simp only [decide_true,marked_tower_physical_ENTIRE_root_proper_color_zero]

theorem marked_tower_physical_root_ENTIRE_filler_profile (q : frame.quotient)
    (own : MarkedTowerPhysicalUnmarkedOwnSlots frame marks q) :
    markedTowerPhysicalSlotProfile vertices frame marks q=(false,false,1,0) := by
  have singleton := marked_tower_physical_native_ENTIRE_own_singleton_slots frame marks q own
  have thin : ¬MarkedTowerPhysicalCellFat frame q := fun fat => own.2.2 ⟨own.1,fat⟩
  change (decide (q=frame.root),decide (marks (frame.entry q)),
    markedTowerPhysicalProperCellColorCount vertices frame marks false q,
    markedTowerPhysicalProperCellColorCount vertices frame marks true q)=_
  simp only [own.1,singleton.2,decide_false,
    marked_tower_physical_ENTIRE_thin_proper_color_indicator vertices frame marks _ _ thin,
    ne_eq,not_false_eq_true,true_and,ite_true,Bool.false_eq_true,ite_false]

theorem marked_tower_physical_root_ENTIRE_marked_slot_profile (q : frame.quotient)
    (single : markedTowerPhysicalSingletonSlots frame marks q) :
    markedTowerPhysicalSlotProfile vertices frame marks q=(false,true,0,1) := by
  obtain ⟨a,marked,member⟩ := single.2.1
  have point := marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame q single.2.2 ⟨a,member⟩
  have entryMark : marks (frame.entry q) := point ▸ marked
  change (decide (q=frame.root),decide (marks (frame.entry q)),
    markedTowerPhysicalProperCellColorCount vertices frame marks false q,
    markedTowerPhysicalProperCellColorCount vertices frame marks true q)=_
  simp only [single.1,entryMark,decide_false,decide_true,
    marked_tower_physical_ENTIRE_thin_proper_color_indicator vertices frame marks _ _ single.2.2,
    ne_eq,not_false_eq_true,true_and,ite_true,Bool.true_eq_false,ite_false]

theorem marked_tower_physical_root_ENTIRE_child_slot_profile
    (i : Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) :
    let q := (indexing.forward i).val
    let cell := subtypeListing vertices (fun a => frame.owner a=q)
    markedTowerPhysicalSlotProfile vertices frame marks q=
      (false,decide (marks (frame.entry q)),
        cell.elements.length-selectionSize cell.elements (fun a => marks a.val),
        selectionSize cell.elements (fun a => marks a.val)) := by
  dsimp only
  let q := (indexing.forward i).val
  change (decide (q=frame.root),_,
    markedTowerPhysicalProperCellColorCount vertices frame marks false q,
    markedTowerPhysicalProperCellColorCount vertices frame marks true q)=_
  have proper : q≠frame.root := (indexing.forward i).property.1
  rw [marked_tower_physical_ENTIRE_ordered_child_color_size_mark_parameters vertices frame marks indexing i false,
    marked_tower_physical_ENTIRE_ordered_child_color_size_mark_parameters vertices frame marks indexing i true]
  simp only [proper,decide_false,Bool.false_eq_true,ite_false,ite_true]

theorem marked_tower_physical_root_ENTIRE_extracted_slot_profile_coordinates
    (q : MarkedTowerNumericRootProfileSlot
      (markedTowerPhysicalRootExtractedNumericLoop vertices frame marks indexing)) :
    markedTowerPhysicalSlotProfile vertices frame marks
      ((markedTowerPhysicalRootExtractedSlotLabels vertices frame marks indexing).forward q)=
        markedTowerNumericRootArithmeticSlotProfile
          (markedTowerPhysicalRootExtractedNumericLoop vertices frame marks indexing)
          (decide (marks (frame.entry frame.root))) q := by
  cases q with
  | none =>
    change markedTowerPhysicalSlotProfile vertices frame marks frame.root=_
    exact marked_tower_physical_root_ENTIRE_root_profile vertices frame marks
  | some q =>
    cases q with
    | inl i =>
      let physical := (markedTowerPhysicalRootExtractedFillerLabels vertices frame marks indexing).forward i
      change markedTowerPhysicalSlotProfile vertices frame marks physical.val=_
      exact marked_tower_physical_root_ENTIRE_filler_profile vertices frame marks physical.val physical.property
    | inr q =>
      cases q with
      | inl i =>
        let physical := (markedTowerPhysicalRootExtractedMarkLabels vertices frame marks indexing).forward i
        change markedTowerPhysicalSlotProfile vertices frame marks physical.val=_
        exact marked_tower_physical_root_ENTIRE_marked_slot_profile vertices frame marks physical.val physical.property
      | inr i =>
        let index := (finLabelIso (marked_tower_physical_root_ENTIRE_extracted_child_row_length vertices frame marks indexing)).forward i
        let physical := (indexing.forward index).val
        have row := marked_tower_physical_root_ENTIRE_extracted_child_row_coordinates vertices frame marks indexing i
        dsimp only at row
        change markedTowerPhysicalSlotProfile vertices frame marks physical=_
        have profile := marked_tower_physical_root_ENTIRE_child_slot_profile vertices frame marks indexing index
        dsimp only at profile
        simp only [markedTowerNumericRootArithmeticSlotProfile,markedTowerNumericRootProfileSlotToReturned,
          markedTowerNumericRootProfileEntryColor,markedTowerNumericRootProfileCount,
          markedTowerNumericReturnedProfileEntryColor,markedTowerNumericReturnedProfileCount,
          reduceCtorEq,decide_false,row]
        exact profile

/-- All original physical slot coordinates survive extraction, through BOTH
    genuine stratum maps and the whole arithmetic histogram. -/
theorem marked_tower_physical_root_ENTIRE_extracted_arithmetic_profile_histogram :
    markedTowerNumericRootArithmeticProfileHistogram
      (markedTowerPhysicalRootExtractedNumericLoop vertices frame marks indexing)
      (decide (marks (frame.entry frame.root)))=
        markedTowerPhysicalProfileHistogram vertices frame marks := by
  let loop := markedTowerPhysicalRootExtractedNumericLoop vertices frame marks indexing
  let labels := markedTowerPhysicalRootExtractedSlotLabels vertices frame marks indexing
  let colored : ColoredLabelIso (markedTowerNumericRootArithmeticSlotProfile loop (decide (marks (frame.entry frame.root))))
      (markedTowerPhysicalSlotProfile vertices frame marks) :=
    ⟨labels,marked_tower_physical_root_ENTIRE_extracted_slot_profile_coordinates vertices frame marks indexing⟩
  funext profile
  exact colored_label_fiber_sizes (markedTowerNumericRootProfileSlotListing loop) frame.vertices _ _ colored profile

end ExtractRootArithmetic



section RootRealizedChildren
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
variable (loop : MarkedTowerNumericRootProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

theorem marked_tower_numeric_root_ENTIRE_entry_shape_nonroot_cell_size
    (q : MarkedTowerNumericRootProfileSlot loop) (proper : q≠none) :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    let slot := (markedTowerNumericRootEntrySlotLabels vertices header marks loop).forward q
    let cell := subtypeListing vertices (fun a => frame.owner a=slot)
    cell.elements.length=markedTowerNumericRootProfileCount loop false q+markedTowerNumericRootProfileCount loop true q ∧
    selectionSize cell.elements (fun a => marks a.val)=markedTowerNumericRootProfileCount loop true q := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
  let cell := subtypeListing vertices (fun a => frame.owner a=names.forward q)
  change cell.elements.length=markedTowerNumericRootProfileCount loop false q+markedTowerNumericRootProfileCount loop true q ∧
    selectionSize cell.elements (fun a => marks a.val)=markedTowerNumericRootProfileCount loop true q
  have headerPin : frame.entry frame.root=header := marked_tower_numeric_root_ENTIRE_physical_entry_header vertices header marks loop
  have nonroot : names.forward q≠frame.root := fun same => proper (label_iso_injective names same)
  have counts (color : Bool) : selectionSize cell.elements (fun a => decide (marks a.val)=color)=
      markedTowerNumericRootProfileCount loop color q := by
    have same := marked_tower_numeric_root_ENTIRE_entry_shape_color_populations vertices header marks loop color q
    have tagged : (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
        (fun a => frame.owner a.val) (names.forward q)).elements.length=markedTowerNumericRootProfileCount loop color q := by
      unfold markedTowerPhysicalLabelPool
      rw [headerPin]
      exact same
    exact (marked_tower_physical_ENTIRE_nonroot_colored_cell_population vertices frame marks (names.forward q) nonroot color).symm.trans tagged
  have marked : selectionSize cell.elements (fun a => marks a.val)=markedTowerNumericRootProfileCount loop true q := by
    simpa only [decide_eq_true_eq] using counts true
  have plain : selectionSize cell.elements (fun a => ¬marks a.val)=markedTowerNumericRootProfileCount loop false q := by
    simpa only [decide_eq_false_iff_not] using counts false
  have split := subset_and_complement_size cell (fun a => marks a.val)
  rw [selection_size_listing,selection_size_listing,marked,plain] at split
  exact ⟨by omega,marked⟩

public theorem fr501_listing_two_iff {A : Type} (listing : FiniteListing A) :
    (∃ a b : A,a≠b) ↔ 2≤listing.elements.length := by
  constructor
  · rintro ⟨a,b,different⟩
    have unique : ([a,b] : List A).Nodup := by simp [different]
    have bound := unique.length_le_of_subset (fun z _ => listing.complete z)
    simpa only [List.length_cons,List.length_nil] using bound
  · intro bound
    cases items : listing.elements with
    | nil => simp only [items,List.length_nil] at bound; omega
    | cons a tail =>
      cases tail with
      | nil => simp only [items,List.length_cons,List.length_nil] at bound; omega
      | cons b tail =>
        have unique := listing.nodup
        rw [items] at unique
        exact ⟨a,b,fun same => (List.nodup_cons.mp unique).1 (List.mem_cons.mpr (Or.inl same))⟩

theorem marked_tower_numeric_root_ENTIRE_entry_shape_fat_slots
    (q : MarkedTowerNumericRootProfileSlot loop) :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    let slot := (markedTowerNumericRootEntrySlotLabels vertices header marks loop).forward q
    MarkedTowerPhysicalCellFat frame slot ↔ ∃ i : Fin loop.children.length,q=some (.inr (.inr i)) := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
  have fatSize (q : MarkedTowerNumericRootProfileSlot loop) :
      MarkedTowerPhysicalCellFat frame (names.forward q) ↔
        2≤(subtypeListing vertices (fun a => frame.owner a=names.forward q)).elements.length := by
    have members : MarkedTowerPhysicalCellFat frame (names.forward q) ↔
        ∃ a b : {a : C // frame.owner a=names.forward q},a≠b := by
      constructor
      · rintro ⟨a,b,first,second,different⟩
        exact ⟨⟨a,first⟩,⟨b,second⟩,fun same => different (congrArg Subtype.val same)⟩
      · rintro ⟨a,b,different⟩
        exact ⟨a.val,b.val,a.property,b.property,fun same => different (Subtype.ext same)⟩
    exact members.trans (fr501_listing_two_iff _)
  cases q with
  | none =>
    have absent : ¬MarkedTowerPhysicalCellFat frame (names.forward none) := by
      rintro ⟨a,b,first,second,different⟩
      exact different ((frame.singletonRoot a first).trans (frame.singletonRoot b second).symm)
    exact ⟨fun h => (absent h).elim,fun ⟨i,same⟩ => by cases same⟩
  | some q =>
    rw [fatSize,(marked_tower_numeric_root_ENTIRE_entry_shape_nonroot_cell_size vertices header marks loop (some q) (by simp)).1]
    cases q with
    | inl i => simp [markedTowerNumericRootProfileCount,markedTowerNumericRootProfileSlotToReturned,markedTowerNumericReturnedProfileCount]
    | inr q =>
      cases q with
      | inl i => simp [markedTowerNumericRootProfileCount,markedTowerNumericRootProfileSlotToReturned,markedTowerNumericReturnedProfileCount]
      | inr i =>
        have guard := loop.guards (markedTowerNumericReturnedProfileRow loop i) (List.getElem_mem i.isLt)
        have bounded : (markedTowerNumericReturnedProfileRow loop i).2.1≤(markedTowerNumericReturnedProfileRow loop i).1 := by omega
        simp only [markedTowerNumericRootProfileCount,markedTowerNumericRootProfileSlotToReturned,
          markedTowerNumericReturnedProfileCount,Bool.false_eq_true,ite_false,ite_true,
          Option.some.injEq,Sum.inr.injEq,exists_eq',Nat.sub_add_cancel bounded]
        exact ⟨fun _ => True.intro,fun _ => guard.1⟩

theorem marked_tower_numeric_root_ENTIRE_entry_shape_child_slots
    (q : MarkedTowerNumericRootProfileSlot loop) :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    let slot := (markedTowerNumericRootEntrySlotLabels vertices header marks loop).forward q
    markedTowerPhysicalChildSlots frame slot ↔ ∃ i : Fin loop.children.length,q=some (.inr (.inr i)) := by
  dsimp only
  have fat := marked_tower_numeric_root_ENTIRE_entry_shape_fat_slots vertices header marks loop q
  constructor
  · exact fun child => fat.mp child.2
  · rintro ⟨i,same⟩
    refine ⟨?_,fat.mpr ⟨i,same⟩⟩
    intro root
    have original := label_iso_injective (markedTowerNumericRootEntrySlotLabels vertices header marks loop) root
    rw [same] at original
    cases original

noncomputable def markedTowerNumericRootChildSlotLabels :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    LabelIso (Fin loop.children.length) {q : frame.quotient // markedTowerPhysicalChildSlots frame q} := by
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
  let raw := fun i : Fin loop.children.length => (some (.inr (.inr i)) : MarkedTowerNumericRootProfileSlot loop)
  have included (i : Fin loop.children.length) : markedTowerPhysicalChildSlots frame (names.forward (raw i)) :=
    (marked_tower_numeric_root_ENTIRE_entry_shape_child_slots vertices header marks loop (raw i)).mpr ⟨i,rfl⟩
  have entire (q : {q : frame.quotient // markedTowerPhysicalChildSlots frame q}) : ∃ i : Fin loop.children.length,q.val=names.forward (raw i) := by
    have actual : markedTowerPhysicalChildSlots frame (names.forward (names.backward q.val)) := by
      exact (congrArg (markedTowerPhysicalChildSlots frame) (names.right_inverse q.val)).symm ▸ q.property
    obtain ⟨i,same⟩ := (marked_tower_numeric_root_ENTIRE_entry_shape_child_slots vertices header marks loop _).mp actual
    exact ⟨i,(names.right_inverse q.val).symm.trans (congrArg names.forward same)⟩
  refine ⟨fun i => ⟨names.forward (raw i),included i⟩,fun q => Classical.choose (entire q),?_,?_⟩
  · intro i
    have same := label_iso_injective names (Classical.choose_spec (entire ⟨names.forward (raw i),included i⟩))
    exact (Sum.inr.inj (Sum.inr.inj (Option.some.inj same))).symm
  · intro q
    exact Subtype.ext (Classical.choose_spec (entire q)).symm

theorem marked_tower_numeric_root_ENTIRE_realized_child_count :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)=loop.children.length := by
  let labels := markedTowerNumericRootChildSlotLabels vertices header marks loop
  have count := bijection_listing_length (finListing loop.children.length)
    (subtypeListing (markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)).vertices
      (markedTowerPhysicalChildSlots (markedTowerFiniteEntryShapeFrame vertices
        (markedTowerNumericRootEntryShape vertices header marks loop))))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [fin_listing_length,selection_size_listing] at count
  exact count.symm

end RootRealizedChildren

/-- Exact support in both directions, derived from physical owners and entry
    colors. No grammar hypothesis restricts the original root population. -/
theorem marked_tower_root_ENTIRE_arithmetic_profile_support_iff
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerNumericPhysicalProfile) :
    (∃ shape : MarkedTowerFiniteNativeShape vertices header marks none,
      markedTowerFiniteNativeShapeProfileHistogram vertices header marks shape=profile) ↔
    (∃ loop : MarkedTowerNumericRootProfileLoop
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length,
      markedTowerNumericRootArithmeticProfileHistogram loop (decide (marks header))=profile) := by
  constructor
  · rintro ⟨shape,same⟩
    let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
    let indexing := markedTowerPhysicalActualNativeChildIndexing frame
    let loop := markedTowerPhysicalRootExtractedNumericLoop vertices frame marks indexing
    have recovered := marked_tower_physical_root_ENTIRE_extracted_arithmetic_profile_histogram
      vertices frame marks indexing
    have headerPin : frame.entry frame.root=header := shape.property.1
    have physical : markedTowerPhysicalProfileHistogram vertices frame marks=
        markedTowerFiniteNativeShapeProfileHistogram vertices header marks shape := by
      unfold markedTowerPhysicalProfileHistogram markedTowerPhysicalSlotProfile
      rw [headerPin]
      rfl
    have color := congrArg (fun a => decide (marks a)) headerPin
    have colors := congrArg (markedTowerNumericRootArithmeticProfileHistogram loop) color
    have witness : ∃ arithmetic : MarkedTowerNumericRootProfileLoop
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length
        (markedTowerPhysicalLabelPool vertices frame marks true).elements.length,
      markedTowerNumericRootArithmeticProfileHistogram arithmetic (decide (marks header))=profile :=
      ⟨loop,colors.symm.trans (recovered.trans (physical.trans same))⟩
    have pools (color : Bool) : (markedTowerPhysicalLabelPool vertices frame marks color).elements.length=
        (markedTowerNumericProperColorPool vertices header marks color).elements.length :=
      congrArg (fun point : C => (subtypeListing vertices (fun a => a≠point ∧ decide (marks a)=color)).elements.length) headerPin
    have parameters :
        ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length,
          (markedTowerPhysicalLabelPool vertices frame marks true).elements.length)=
        ((markedTowerNumericProperColorPool vertices header marks false).elements.length,
          (markedTowerNumericProperColorPool vertices header marks true).elements.length) :=
      Prod.ext (pools false) (pools true)
    exact (congrArg (fun populations : Nat×Nat =>
      ∃ arithmetic : MarkedTowerNumericRootProfileLoop populations.1 populations.2,
        markedTowerNumericRootArithmeticProfileHistogram arithmetic (decide (marks header))=profile) parameters).mp witness
  · rintro ⟨loop,same⟩
    exact ⟨markedTowerNumericRootNativeShape vertices header marks loop,
      (marked_tower_numeric_root_ENTIRE_arithmetic_profile_realized vertices header marks loop).trans same⟩

public theorem fr501_row_sum_split (rows : List MarkedTowerNumericChildRow)
    (guards : ∀ row ∈ rows, row.2.1≤row.1) :
    (rows.map (fun row => row.1-row.2.1)).sum +
      (rows.map (fun row => row.2.1)).sum = (rows.map (fun row => row.1)).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have head := guards row List.mem_cons_self
    have tail := ih (fun q member => guards q (List.mem_cons_of_mem row member))
    simp only [List.map_cons,List.sum_cons]
    omega

public theorem fr501_row_length_bound (rows : List MarkedTowerNumericChildRow)
    (guards : ∀ row ∈ rows, 2≤row.1) :
    rows.length≤(rows.map (fun row => row.1)).sum := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have head := guards row List.mem_cons_self
    have tail := ih (fun q member => guards q (List.mem_cons_of_mem row member))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- All loop bounds follow from the two entire physical color totals. -/
theorem marked_tower_root_ENTIRE_arithmetic_loop_bounds {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) :
    loop.sing≤plain ∧ loop.sigma≤marks ∧ loop.children.length≤plain+marks ∧
    ∀ row ∈ loop.children, row.1≤plain+marks ∧ row.2.1≤marks := by
  have split := fr501_row_sum_split loop.children (fun row member => by
    have guard := loop.guards row member; omega)
  have length := fr501_row_length_bound loop.children (fun row member => (loop.guards row member).1)
  have plainTotal := loop.plainTotal
  have markTotal := loop.markTotal
  refine ⟨by omega,by omega,by omega,?_⟩
  intro row member
  have size := nat_member_le_list_sum (List.mem_map.mpr ⟨row,member,rfl⟩ :
    row.1 ∈ loop.children.map (fun row => row.1))
  have marked := nat_member_le_list_sum (List.mem_map.mpr ⟨row,member,rfl⟩ :
    row.2.1 ∈ loop.children.map (fun row => row.2.1))
  exact ⟨by omega,by omega⟩

public theorem fr501_word_supported {A : Type} (alphabet : List A) (word : List A)
    (supported : ∀ a ∈ word,a∈alphabet) : word∈fixedWordCandidates alphabet word.length := by
  induction word with
  | nil => exact List.mem_singleton.mpr rfl
  | cons a word ih =>
    exact List.mem_flatMap.mpr ⟨a,supported a List.mem_cons_self,
      List.mem_map.mpr ⟨word,ih (fun b member => supported b (List.mem_cons_of_mem a member)),rfl⟩⟩

theorem marked_tower_root_ENTIRE_arithmetic_loop_raw_complete {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) :
    markedTowerReturnedArithmeticLoopRaw loop ∈ markedTowerReturnedArithmeticLoopCandidates plain marks := by
  have bounds := marked_tower_root_ENTIRE_arithmetic_loop_bounds loop
  apply List.mem_flatMap.mpr
  refine ⟨loop.sing,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨loop.sigma,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨loop.children.length,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨loop.children,fr501_word_supported _ _ ?_,rfl⟩
  intro row member
  have bounded := bounds.2.2.2 row member
  apply List.mem_flatMap.mpr
  refine ⟨row.1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨row.2.1,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨row.2.2,boolListing.complete _,rfl⟩

def MarkedTowerRootArithmeticLoopCandidateValid (plain marks : Nat)
    (candidate : Nat×Nat×List MarkedTowerNumericChildRow) : Prop :=
  candidate.1+(candidate.2.2.map (fun row => row.1-row.2.1)).sum=plain ∧
  candidate.2.1+(candidate.2.2.map (fun row => row.2.1)).sum=marks ∧
  ∀ row ∈ candidate.2.2,2≤row.1 ∧ bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1

def markedTowerRootArithmeticLoopFromRaw {plain marks : Nat}
    (code : {candidate : Nat×Nat×List MarkedTowerNumericChildRow //
      MarkedTowerRootArithmeticLoopCandidateValid plain marks candidate}) :
    MarkedTowerNumericRootProfileLoop plain marks :=
  ⟨code.val.1,code.val.2.1,code.val.2.2,by have total := code.property.1; omega,
    code.property.2.1,code.property.2.2⟩

/-- ALL root words, enumerated with the root's exact plain/marked bounds and
    conservation guards, independently of the physical graph population. -/
noncomputable def markedTowerRootArithmeticLoopListing (plain marks : Nat) :
    FiniteListing (MarkedTowerNumericRootProfileLoop plain marks) where
  elements := (subtypeVertices (MarkedTowerRootArithmeticLoopCandidateValid plain marks)
    (markedTowerReturnedArithmeticLoopCandidates plain marks)).map markedTowerRootArithmeticLoopFromRaw
  nodup := by
    apply nodup_map_on (subtypeVertices_nodup _ (marked_tower_returned_ENTIRE_arithmetic_loop_candidates_nodup plain marks))
    intro first _ second _ same
    exact Subtype.ext (congrArg markedTowerReturnedArithmeticLoopRaw same)
  complete := by
    intro loop
    let raw : {candidate : Nat×Nat×List MarkedTowerNumericChildRow //
      MarkedTowerRootArithmeticLoopCandidateValid plain marks candidate} :=
      ⟨markedTowerReturnedArithmeticLoopRaw loop,by
        change loop.sing+(loop.children.map (fun row => row.1-row.2.1)).sum=plain
        have total := loop.plainTotal
        omega,
        loop.markTotal,loop.guards⟩
    have member := subtypeVertices_complete (markedTowerReturnedArithmeticLoopCandidates plain marks)
      (fun code valid => marked_tower_root_ENTIRE_arithmetic_loop_raw_complete
        (markedTowerRootArithmeticLoopFromRaw ⟨code,valid⟩)) raw
    exact List.mem_map.mpr ⟨raw,member,marked_tower_returned_ENTIRE_arithmetic_loop_raw_injective _ _ rfl⟩

/-- Literal bounded sigma/J/sing rows, retaining ALL supported zero-mark fat
    rows until the actual accepted native coefficient removes them. -/
theorem marked_tower_root_ENTIRE_arithmetic_loop_listing_literal_rows (plain marks : Nat) :
    ((markedTowerRootArithmeticLoopListing plain marks).elements.map markedTowerReturnedArithmeticLoopRaw)=
      (markedTowerReturnedArithmeticLoopCandidates plain marks).filter
        (fun code => decide (MarkedTowerRootArithmeticLoopCandidateValid plain marks code)) := by
  simp only [markedTowerRootArithmeticLoopListing,List.map_map]
  change (subtypeVertices (MarkedTowerRootArithmeticLoopCandidateValid plain marks)
    (markedTowerReturnedArithmeticLoopCandidates plain marks)).map Subtype.val=_
  exact subtypeVertices_values _ _

abbrev MarkedTowerRootArithmeticProfiles (plain marks : Nat) (rootColor : Bool) :=
  FiniteTagImage (fun loop : MarkedTowerNumericRootProfileLoop plain marks =>
    markedTowerNumericRootArithmeticProfileHistogram loop rootColor)

noncomputable def markedTowerRootArithmeticProfilesListing (plain marks : Nat) (rootColor : Bool) :
    FiniteListing (MarkedTowerRootArithmeticProfiles plain marks rootColor) :=
  finiteTagImageListing (markedTowerRootArithmeticLoopListing plain marks)
    (fun loop => markedTowerNumericRootArithmeticProfileHistogram loop rootColor)

section RootIndependentArithmeticCensus
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)

noncomputable def markedTowerOriginalRootArithmeticProfileLabels :
    LabelIso (MarkedTowerFiniteRootNumericProfiles vertices header marks)
      (MarkedTowerRootArithmeticProfiles
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))) where
  forward profile := ⟨profile.val,(marked_tower_root_ENTIRE_arithmetic_profile_support_iff
    vertices header marks profile.val).mp profile.property⟩
  backward profile := ⟨profile.val,(marked_tower_root_ENTIRE_arithmetic_profile_support_iff
    vertices header marks profile.val).mpr profile.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

noncomputable def markedTowerNumericRootOriginalRCensus
    (loop : MarkedTowerNumericRootProfileLoop
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length) : Nat :=
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  (markedTowerPhysicalSlotAllocationFactor vertices frame marks *
    markedTowerFiniteRootRKeyNumerator (2*vertices.elements.length) vertices frame marks) /
    (markedTowerPhysicalProfileNamingFactor vertices frame marks * Factorial loop.children.length)

variable (profile : MarkedTowerRootArithmeticProfiles
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)))

noncomputable def markedTowerIndependentRootArithmeticProfileLoop :
    MarkedTowerNumericRootProfileLoop
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length := Classical.choose profile.property

noncomputable def markedTowerIndependentRootArithmeticRCensus : Nat :=
  markedTowerNumericRootOriginalRCensus vertices header marks
    (markedTowerIndependentRootArithmeticProfileLoop vertices header marks profile)

/-- Every independent arithmetic histogram has precisely its original whole
    graph population. The protected degree-only R numerator and BOTH physical
    naming divisions survive transport to the independent realization. -/
theorem marked_tower_original_root_ENTIRE_independent_arithmetic_profile_R_census :
    (markedTowerFiniteOriginalRootNumericProfileGraphListing vertices header marks
      ((markedTowerOriginalRootArithmeticProfileLabels vertices header marks).backward profile)).elements.length=
      markedTowerIndependentRootArithmeticRCensus vertices header marks profile := by
  let loop := markedTowerIndependentRootArithmeticProfileLoop vertices header marks profile
  let physical := markedTowerNumericRootRealizedProfile vertices header marks loop
  have same : (markedTowerOriginalRootArithmeticProfileLabels vertices header marks).backward profile=physical :=
    Subtype.ext (Classical.choose_spec profile.property).symm
  rw [same,marked_tower_ENTIRE_original_root_numeric_profile_graph_census]
  have headerPin := marked_tower_numeric_root_ENTIRE_physical_entry_header vertices header marks loop
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  change frame.entry frame.root=header at headerPin
  have histogram : markedTowerPhysicalProfileHistogram vertices frame marks=physical.val := by
    unfold markedTowerPhysicalProfileHistogram markedTowerPhysicalSlotProfile
    rw [headerPin]
    exact marked_tower_numeric_root_ENTIRE_arithmetic_profile_realized vertices header marks loop
  have reference := marked_tower_finite_root_ENTIRE_numeric_profile_census_reference_independent
    (2*vertices.elements.length) vertices header marks physical frame headerPin histogram
  rw [←reference]
  unfold markedTowerIndependentRootArithmeticRCensus markedTowerNumericRootOriginalRCensus
  dsimp only
  have children : selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)=loop.children.length := by
    exact marked_tower_numeric_root_ENTIRE_realized_child_count vertices header marks loop
  rw [children,marked_tower_finite_root_ENTIRE_R_numerator_ALL_key_indexing]


omit profile in
/-- The ENTIRE original root graph population, partitioned over independently
    bounded arithmetic histograms with its actual physical allocations and R
    coefficients. Both physical naming divisions are retained. -/
theorem marked_tower_original_root_ENTIRE_ALL_independent_arithmetic_profiles_R_census :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      ((markedTowerRootArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (decide (marks header))).elements.map
        (fun arithmetic => markedTowerIndependentRootArithmeticRCensus vertices header marks arithmetic)).sum := by
  rw [marked_tower_ENTIRE_original_root_graph_ALL_numeric_profile_partition]
  apply weighted_sum_relabel (markedTowerFiniteRootNumericProfilesListing vertices header marks)
    (markedTowerRootArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)))
    (markedTowerOriginalRootArithmeticProfileLabels vertices header marks)
  intro actual
  have counted := marked_tower_original_root_ENTIRE_independent_arithmetic_profile_R_census
    vertices header marks
    ((markedTowerOriginalRootArithmeticProfileLabels vertices header marks).forward actual)
  rw [LabelIso.left_inverse] at counted
  exact counted

end RootIndependentArithmeticCensus

end ReducibleFlow.Formal

/-! FR502: Whole original root binomial/entry census and exact repeated-child
word cancellation through independent physical naming and accepted stocks.
Literal fixed-index root production and mandatory whole PROGRAM remain open. -/

namespace ReducibleFlow.Formal
open Classical

public theorem fr502_ordinal_row_map {A : Type} (rows : List A) {B : Type} (read : A → B) :
    ((finListing rows.length).elements.map (fun i => read (rows[i.val]'i.isLt)))=rows.map read := by
  apply List.ext_getElem
  · simp only [List.length_map,fin_listing_length]
  · intro k first second
    simp only [finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast]

public theorem fr502_option_listing_elements {A : Type} (listing : FiniteListing A) :
    (optionListing listing).elements=none::listing.elements.map some := by
  change uniqueList (none::listing.elements.map some)=_
  apply uniqueList_eq_of_nodup
  refine List.nodup_cons.mpr ⟨?_,?_⟩
  · intro included
    obtain ⟨a,_,same⟩ := List.mem_map.mp included
    cases same
  · exact nodup_map_on listing.nodup (fun _ _ _ _ same => Option.some.inj same)



def markedTowerRootArithmeticChildTag (row : MarkedTowerNumericChildRow) : Bool×Bool×Nat×Nat :=
  (markedTowerReturnedArithmeticChildTag row).2

def markedTowerRootArithmeticProfileWord {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool) :
    List (Bool×Bool×Nat×Nat) :=
  [(true,rootColor,0,0)] ++ List.replicate loop.sing (false,false,1,0) ++
    List.replicate loop.sigma (false,true,0,1) ++ loop.children.map markedTowerRootArithmeticChildTag

theorem marked_tower_root_ENTIRE_arithmetic_slot_profile_word {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool) :
    ((markedTowerNumericRootProfileSlotListing loop).elements.map
      (markedTowerNumericRootArithmeticSlotProfile loop rootColor))=
        markedTowerRootArithmeticProfileWord loop rootColor := by
  simp only [markedTowerNumericRootProfileSlotListing,fr502_option_listing_elements,List.map_cons,List.map_map,
    sumListing,List.map_append]
  simp only [markedTowerNumericRootArithmeticSlotProfile,markedTowerNumericRootProfileEntryColor,
    markedTowerNumericRootProfileCount,markedTowerNumericRootProfileSlotToReturned,
    markedTowerNumericReturnedProfileEntryColor,markedTowerNumericReturnedProfileCount,
    reduceCtorEq,Option.some.injEq,decide_false,decide_true,ite_true,ite_false,
    Bool.false_eq_true,Nat.add_zero,Function.comp_def]
  rw [fr485_map_constant,fr485_map_constant,fin_listing_length,fin_listing_length]
  change [(true,rootColor,0,0)] ++ (List.replicate loop.sing (false,false,1,0) ++
    (List.replicate loop.sigma (false,true,0,1) ++
      ((finListing loop.children.length).elements.map (fun i =>
        markedTowerRootArithmeticChildTag (loop.children[i.val]'i.isLt)))))=_
  rw [fr502_ordinal_row_map]
  simp only [markedTowerRootArithmeticProfileWord,List.append_assoc]

theorem marked_tower_root_ENTIRE_arithmetic_histogram_word_count {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool)
    (tag : Bool×Bool×Nat×Nat) :
    markedTowerNumericRootArithmeticProfileHistogram loop rootColor tag=
      (markedTowerRootArithmeticProfileWord loop rootColor).count tag := by
  have counted := fr485_fiber_map_count (markedTowerNumericRootProfileSlotListing loop)
    (markedTowerNumericRootArithmeticSlotProfile loop rootColor) tag
  rw [marked_tower_root_ENTIRE_arithmetic_slot_profile_word] at counted
  exact counted

/-- Adding a unique fresh-tagged singleton compares abstract profile words
    only; no physical fresh label is reserved by the original root. -/
theorem marked_tower_root_ENTIRE_arithmetic_word_returned_extension {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool) :
    (markedTowerReturnedArithmeticProfileWord loop rootColor).Perm
      ((true,false,false,1,0)::(markedTowerRootArithmeticProfileWord loop rootColor).map
        (fun tag => (false,tag))) := by
  simp only [markedTowerReturnedArithmeticProfileWord,markedTowerRootArithmeticProfileWord,
    List.map_append,List.map_cons,List.map_nil,List.map_replicate,List.map_map,
    markedTowerRootArithmeticChildTag,markedTowerReturnedArithmeticChildTag,Function.comp_def]
  exact List.Perm.swap _ _ _

noncomputable def markedTowerRootArithmeticProfileNamingFactor {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool) : Nat :=
  fr485BagFactor (markedTowerRootArithmeticProfileWord loop rootColor)

/-- Every repeated child row, filler and marked singleton has exactly its
    original physical naming multiplicity, without a root return reservation. -/
theorem marked_tower_root_ENTIRE_arithmetic_profile_factorial_product {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool) :
    markedTowerRootArithmeticProfileNamingFactor loop rootColor=
      Factorial loop.sing * Factorial loop.sigma * markedTowerReturnedArithmeticRowStabilizer loop := by
  have returned := marked_tower_returned_ENTIRE_arithmetic_profile_factorial_product loop rootColor
  change fr485BagFactor (markedTowerReturnedArithmeticProfileWord loop rootColor)=_ at returned
  have extended := fr485_bag_permutation (marked_tower_root_ENTIRE_arithmetic_word_returned_extension loop rootColor)
  have fresh : (true,false,false,1,0)∉(markedTowerRootArithmeticProfileWord loop rootColor).map (fun tag => (false,tag)) := by
    simp
  have singleton := fr485_bag_replicate
    ((markedTowerRootArithmeticProfileWord loop rootColor).map (fun tag => (false,tag)))
    (true,false,false,1,0) fresh 1
  simp only [List.replicate_one,List.singleton_append,Factorial,Nat.zero_add,Nat.one_mul] at singleton
  have embedding := fr485_bag_injective_map (markedTowerRootArithmeticProfileWord loop rootColor)
    (fun tag => (false,tag)) (fun _ _ _ _ same => congrArg Prod.snd same)
  exact embedding.symm.trans (singleton.symm.trans (extended.symm.trans returned))

/-- Equality of the complete root histogram is exactly equality after the
    abstract fresh-tag extension; no physical return is introduced. -/
theorem marked_tower_root_ENTIRE_arithmetic_histogram_returned_iff {plain marks : Nat}
    (first second : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool) :
    markedTowerNumericRootArithmeticProfileHistogram first rootColor=
      markedTowerNumericRootArithmeticProfileHistogram second rootColor ↔
    markedTowerNumericReturnedArithmeticProfileHistogram first rootColor=
      markedTowerNumericReturnedArithmeticProfileHistogram second rootColor := by
  constructor
  · intro same
    have words : (markedTowerRootArithmeticProfileWord first rootColor).Perm
        (markedTowerRootArithmeticProfileWord second rootColor) := by
      apply List.perm_iff_count.mpr
      intro tag
      exact (marked_tower_root_ENTIRE_arithmetic_histogram_word_count first rootColor tag).symm.trans
        ((congrFun same tag).trans (marked_tower_root_ENTIRE_arithmetic_histogram_word_count second rootColor tag))
    have extended := (words.map (fun tag => (false,tag))).cons (true,false,false,1,0)
    have returned := (marked_tower_root_ENTIRE_arithmetic_word_returned_extension first rootColor).trans
      (extended.trans (marked_tower_root_ENTIRE_arithmetic_word_returned_extension second rootColor).symm)
    funext tag
    rw [marked_tower_returned_ENTIRE_arithmetic_histogram_word_count,
      marked_tower_returned_ENTIRE_arithmetic_histogram_word_count]
    exact (List.perm_iff_count.mp returned) tag
  · intro same
    have words : (markedTowerReturnedArithmeticProfileWord first rootColor).Perm
        (markedTowerReturnedArithmeticProfileWord second rootColor) := by
      apply List.perm_iff_count.mpr
      intro tag
      exact (marked_tower_returned_ENTIRE_arithmetic_histogram_word_count first rootColor tag).symm.trans
        ((congrFun same tag).trans (marked_tower_returned_ENTIRE_arithmetic_histogram_word_count second rootColor tag))
    have extended := (marked_tower_root_ENTIRE_arithmetic_word_returned_extension first rootColor).symm.trans
      (words.trans (marked_tower_root_ENTIRE_arithmetic_word_returned_extension second rootColor))
    have projected := (List.Perm.cons_inv extended).map Prod.snd
    simp only [List.map_map,Function.comp_def] at projected
    change ((markedTowerRootArithmeticProfileWord first rootColor).map id).Perm
      ((markedTowerRootArithmeticProfileWord second rootColor).map id) at projected
    simp only [List.map_id] at projected
    funext tag
    rw [marked_tower_root_ENTIRE_arithmetic_histogram_word_count,
      marked_tower_root_ENTIRE_arithmetic_histogram_word_count]
    exact (List.perm_iff_count.mp projected) tag

theorem marked_tower_root_ENTIRE_arithmetic_histogram_iff_child_row_permutation {plain marks : Nat}
    (first second : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool) :
    markedTowerNumericRootArithmeticProfileHistogram first rootColor=
      markedTowerNumericRootArithmeticProfileHistogram second rootColor ↔
    first.sing=second.sing ∧ first.sigma=second.sigma ∧ first.children.Perm second.children :=
  (marked_tower_root_ENTIRE_arithmetic_histogram_returned_iff first second rootColor).trans
    (marked_tower_returned_ENTIRE_arithmetic_histogram_iff_child_row_permutation first second rootColor)

abbrev MarkedTowerRootArithmeticHistogramFiber {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool) :=
  {other : MarkedTowerNumericRootProfileLoop plain marks //
    markedTowerNumericRootArithmeticProfileHistogram other rootColor=
      markedTowerNumericRootArithmeticProfileHistogram loop rootColor}

noncomputable def markedTowerRootArithmeticHistogramFiberListing {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool) :
    FiniteListing (MarkedTowerRootArithmeticHistogramFiber loop rootColor) :=
  subtypeListing (markedTowerRootArithmeticLoopListing plain marks) _

def markedTowerRootArithmeticHistogramFiberLabels {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool) :
    LabelIso (MarkedTowerRootArithmeticHistogramFiber loop rootColor)
      (MarkedTowerReturnedArithmeticHistogramFiber loop rootColor) where
  forward other := ⟨other.val,(marked_tower_root_ENTIRE_arithmetic_histogram_returned_iff _ _ rootColor).mp other.property⟩
  backward other := ⟨other.val,(marked_tower_root_ENTIRE_arithmetic_histogram_returned_iff _ _ rootColor).mpr other.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

/-- BOTH maps from independently assigned repeated child rows to the entire
    root arithmetic histogram fiber. -/
noncomputable def markedTowerRootArithmeticAssignmentLabels {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool) :
    LabelIso (MarkedTowerReturnedArithmeticRowAssignment loop) (MarkedTowerRootArithmeticHistogramFiber loop rootColor) :=
  (markedTowerReturnedArithmeticAssignmentLabels loop rootColor).trans
    (markedTowerRootArithmeticHistogramFiberLabels loop rootColor).symm

theorem marked_tower_root_ENTIRE_arithmetic_histogram_fiber_scaled_count {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool) :
    (markedTowerRootArithmeticHistogramFiberListing loop rootColor).elements.length *
      markedTowerReturnedArithmeticRowStabilizer loop=Factorial loop.children.length := by
  let labels := markedTowerRootArithmeticHistogramFiberLabels loop rootColor
  have counted := bijection_listing_length
    (markedTowerRootArithmeticHistogramFiberListing loop rootColor)
    (markedTowerReturnedArithmeticHistogramFiberListing loop rootColor)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [counted]
  exact marked_tower_returned_ENTIRE_arithmetic_histogram_fiber_scaled_count loop rootColor

theorem marked_tower_root_ENTIRE_arithmetic_row_stabilizer_histogram {plain marks : Nat}
    (first second : MarkedTowerNumericRootProfileLoop plain marks) (rootColor : Bool)
    (same : markedTowerNumericRootArithmeticProfileHistogram first rootColor=
      markedTowerNumericRootArithmeticProfileHistogram second rootColor) :
    markedTowerReturnedArithmeticRowStabilizer first=markedTowerReturnedArithmeticRowStabilizer second := by
  have arity := ((marked_tower_root_ENTIRE_arithmetic_histogram_iff_child_row_permutation first second rootColor).mp same).2.2.length_eq
  have lengths : (markedTowerRootArithmeticHistogramFiberListing first rootColor).elements.length=
      (markedTowerRootArithmeticHistogramFiberListing second rootColor).elements.length := by
    unfold markedTowerRootArithmeticHistogramFiberListing
    rw [subtypeListing_length,subtypeListing_length]
    change selectionSize _ (fun loop => markedTowerNumericRootArithmeticProfileHistogram loop rootColor=
      markedTowerNumericRootArithmeticProfileHistogram first rootColor)=_
    rw [same]
    rfl
  have positive := List.length_pos_of_mem
    ((markedTowerRootArithmeticHistogramFiberListing second rootColor).complete ⟨second,rfl⟩)
  have firstCount := marked_tower_root_ENTIRE_arithmetic_histogram_fiber_scaled_count first rootColor
  have secondCount := marked_tower_root_ENTIRE_arithmetic_histogram_fiber_scaled_count second rootColor
  rw [lengths,arity] at firstCount
  exact Nat.eq_of_mul_eq_mul_left positive (firstCount.trans secondCount.symm)

section RootArithmeticFactors
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
variable (loop : MarkedTowerNumericRootProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

theorem marked_tower_numeric_root_ENTIRE_entry_shape_child_row_coordinates
    (i : Fin loop.children.length) :
    let shape := markedTowerNumericRootEntryShape vertices header marks loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    let slot := (markedTowerNumericRootChildSlotLabels vertices header marks loop).forward i
    let cell := subtypeListing vertices (fun a => frame.owner a=slot.val)
    (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry slot.val)))=
      markedTowerNumericReturnedProfileRow loop i := by
  dsimp only
  let raw : MarkedTowerNumericRootProfileSlot loop := some (.inr (.inr i))
  have counts := marked_tower_numeric_root_ENTIRE_entry_shape_nonroot_cell_size vertices header marks loop raw (by simp [raw])
  have color := (marked_tower_numeric_root_ENTIRE_physical_entry_coordinates vertices header marks loop raw).2
  have guard := loop.guards (markedTowerNumericReturnedProfileRow loop i) (List.getElem_mem i.isLt)
  have bounded : (markedTowerNumericReturnedProfileRow loop i).2.1≤(markedTowerNumericReturnedProfileRow loop i).1 := by omega
  have size : (subtypeListing vertices (fun a =>
      (markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)).owner a=
        (markedTowerNumericRootEntrySlotLabels vertices header marks loop).forward raw)).elements.length=
        (markedTowerNumericReturnedProfileRow loop i).1 := by
    simpa only [raw,markedTowerNumericRootProfileCount,markedTowerNumericRootProfileSlotToReturned,markedTowerNumericReturnedProfileCount,Bool.false_eq_true,ite_false,ite_true,
      Option.some.injEq,reduceCtorEq,ite_false,Nat.add_zero,Nat.sub_add_cancel bounded] using counts.1
  apply Prod.ext
  · exact size
  · apply Prod.ext
    · exact counts.2
    · exact color

noncomputable def markedTowerNumericRootChildIndexing :
    let shape := markedTowerNumericRootEntryShape vertices header marks loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    MarkedTowerFiniteNativeChildIndexing frame :=
  (finLabelIso (marked_tower_numeric_root_ENTIRE_realized_child_count vertices header marks loop)).trans
    (markedTowerNumericRootChildSlotLabels vertices header marks loop)

def markedTowerNumericRootArithmeticOwnCount {plain count : Nat}
    (arithmetic : MarkedTowerNumericRootProfileLoop plain count) (color : Bool) :
    MarkedTowerNumericRootProfileSlot arithmetic → Nat
  | none => 0
  | some (.inl _) => if color then 0 else 1
  | some (.inr (.inl _)) => if color then 1 else 0
  | some (.inr (.inr _)) => 0

theorem marked_tower_numeric_root_ENTIRE_entry_shape_own_slot_populations
    (color : Bool) (q : MarkedTowerNumericRootProfileSlot loop) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    let slot := (markedTowerNumericRootEntrySlotLabels vertices header marks loop).forward q
    (if MarkedTowerPhysicalCellFat frame slot then 0 else
      markedTowerPhysicalProperCellColorCount vertices frame marks color slot)=
        markedTowerNumericRootArithmeticOwnCount loop color q := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
  have headerPin : frame.entry frame.root=header :=
    marked_tower_numeric_root_ENTIRE_physical_entry_header vertices header marks loop
  have counts : markedTowerPhysicalProperCellColorCount vertices frame marks color (names.forward q)=
      markedTowerNumericRootProfileCount loop color q := by
    unfold markedTowerPhysicalProperCellColorCount markedTowerPhysicalLabelPool
    rw [headerPin]
    exact marked_tower_numeric_root_ENTIRE_entry_shape_color_populations vertices header marks loop color q
  have fat : MarkedTowerPhysicalCellFat frame (names.forward q) ↔
      ∃ i : Fin loop.children.length,q=some (.inr (.inr i)) :=
    marked_tower_numeric_root_ENTIRE_entry_shape_fat_slots vertices header marks loop q
  change (if MarkedTowerPhysicalCellFat frame (names.forward q) then 0 else
    markedTowerPhysicalProperCellColorCount vertices frame marks color (names.forward q))=_
  rw [counts]
  cases q with
  | none => simp [fat,markedTowerNumericRootProfileCount,markedTowerNumericRootProfileSlotToReturned,
      markedTowerNumericReturnedProfileCount,markedTowerNumericRootArithmeticOwnCount]
  | some q =>
    cases q with
    | inl i => simp [fat,markedTowerNumericRootProfileCount,markedTowerNumericRootProfileSlotToReturned,
        markedTowerNumericReturnedProfileCount,markedTowerNumericRootArithmeticOwnCount]
    | inr q =>
      cases q with
      | inl i => simp [fat,markedTowerNumericRootProfileCount,markedTowerNumericRootProfileSlotToReturned,
          markedTowerNumericReturnedProfileCount,markedTowerNumericRootArithmeticOwnCount]
      | inr i => simp [fat,markedTowerNumericRootArithmeticOwnCount]

theorem marked_tower_numeric_root_ENTIRE_entry_shape_own_color_populations
    (color : Bool) :
    let shape := markedTowerNumericRootEntryShape vertices header marks loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    markedTowerPhysicalOwnColorCount vertices frame marks color=if color then loop.sigma else loop.sing := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
  have carried := weighted_sum_relabel (markedTowerNumericRootProfileSlotListing loop) frame.vertices names
    (markedTowerNumericRootArithmeticOwnCount loop color)
    (fun q => if MarkedTowerPhysicalCellFat frame q then 0 else markedTowerPhysicalProperCellColorCount vertices frame marks color q)
    (fun q => (marked_tower_numeric_root_ENTIRE_entry_shape_own_slot_populations vertices header marks loop color q).symm)
  change markedTowerPhysicalOwnColorCount vertices frame marks color=if color then loop.sigma else loop.sing
  unfold markedTowerPhysicalOwnColorCount
  rw [←carried]
  unfold markedTowerNumericRootProfileSlotListing
  simp only [fr502_option_listing_elements,sumListing,List.map_cons,List.map_append,List.map_map,
    List.sum_cons,List.sum_append,markedTowerNumericRootArithmeticOwnCount,Nat.zero_add,Function.comp_def]
  cases color <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,sum_map_constant,fin_listing_length,
      Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add] <;> omega

theorem marked_tower_numeric_root_ENTIRE_original_ordered_child_rows :
    let shape := markedTowerNumericRootEntryShape vertices header marks loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    let indexing := markedTowerNumericRootChildIndexing vertices header marks loop
    markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing=loop.children := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  let indexing := markedTowerNumericRootChildIndexing vertices header marks loop
  have count : selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)=loop.children.length :=
    marked_tower_numeric_root_ENTIRE_realized_child_count vertices header marks loop
  change markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing=loop.children
  apply List.ext_getElem
  · simp only [markedTowerPhysicalOrderedNumericChildRows,List.length_map,fin_listing_length]
    exact count
  · intro k first second
    have bounded : k<selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame) := by
      simpa only [markedTowerPhysicalOrderedNumericChildRows,List.length_map,fin_listing_length] using first
    let i : Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) := ⟨k,bounded⟩
    let j := (finLabelIso count).forward i
    have coordinates := marked_tower_numeric_root_ENTIRE_entry_shape_child_row_coordinates vertices header marks loop j
    dsimp only at coordinates
    have atIndex : (finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements[k]'(by
        rw [fin_listing_length]; exact bounded)=i := by
      apply Fin.ext
      simp only [finListing,List.getElem_finRange,Fin.val_cast]
      rfl
    let read : Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) → MarkedTowerNumericChildRow := fun index =>
      let slot := (indexing.forward index).val
      let cell := subtypeListing vertices (fun a => frame.owner a=slot)
      (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry slot)))
    change ((finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map read)[k]=loop.children[k]
    have mapped : ((finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map read)[k]'(by
        rw [List.length_map,fin_listing_length]; exact bounded)=
      read ((finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements[k]'(by
        rw [fin_listing_length]; exact bounded)) := by
      simp only [List.getElem_map]
    exact mapped.trans ((congrArg read atIndex).trans coordinates)

/-- The independently realized arithmetic profile has exactly the production
    integer-row allocation weight on its actual ordered physical child cells. -/
theorem marked_tower_numeric_root_ENTIRE_original_integer_row_label_factor :
    let shape := markedTowerNumericRootEntryShape vertices header marks loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    markedTowerPhysicalColorMultinomialFactor vertices frame marks=
      markedTowerNumericOrderedChildBinomialFactor
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (loop.sing) loop.sigma loop.children := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  let indexing := markedTowerNumericRootChildIndexing vertices header marks loop
  have factor := marked_tower_physical_ENTIRE_original_child_numeric_binomial_loop_factor vertices frame marks indexing
  have plain : selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame marks)=loop.sing := by
    apply (marked_tower_physical_ENTIRE_own_plain_color_literal_sing vertices frame marks).symm.trans
    exact marked_tower_numeric_root_ENTIRE_entry_shape_own_color_populations vertices header marks loop false
  have marked : selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks)=loop.sigma := by
    apply (marked_tower_physical_ENTIRE_own_mark_color_literal_sigma vertices frame marks).symm.trans
    exact marked_tower_numeric_root_ENTIRE_entry_shape_own_color_populations vertices header marks loop true
  have headerPin : frame.entry frame.root=header :=
    marked_tower_numeric_root_ENTIRE_physical_entry_header vertices header marks loop
  have pools (color : Bool) : (markedTowerPhysicalLabelPool vertices frame marks color).elements.length=
      (markedTowerNumericProperColorPool vertices header marks color).elements.length := by
    unfold markedTowerPhysicalLabelPool
    rw [headerPin]
    rfl
  have rows : markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing=loop.children :=
    marked_tower_numeric_root_ENTIRE_original_ordered_child_rows vertices header marks loop
  rw [pools false,pools true,plain,marked,rows] at factor
  exact factor

theorem marked_tower_numeric_root_ENTIRE_actual_child_entry_choice
    (i : Fin loop.children.length) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    let slot := (markedTowerNumericRootChildSlotLabels vertices header marks loop).forward i
    let row := markedTowerNumericReturnedProfileRow loop i
    markedTowerPhysicalEntryColorChoiceCount vertices frame marks slot.val=
      if row.2.2 then row.2.1 else row.1-row.2.1 := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  let slot := (markedTowerNumericRootChildSlotLabels vertices header marks loop).forward i
  let cell := subtypeListing vertices (fun a => frame.owner a=slot.val)
  let row := markedTowerNumericReturnedProfileRow loop i
  have coordinates := marked_tower_numeric_root_ENTIRE_entry_shape_child_row_coordinates vertices header marks loop i
  change (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry slot.val)))=row at coordinates
  have size := congrArg (fun r : MarkedTowerNumericChildRow => r.1) coordinates
  have marked := congrArg (fun r : MarkedTowerNumericChildRow => r.2.1) coordinates
  have color := congrArg (fun r : MarkedTowerNumericChildRow => r.2.2) coordinates
  dsimp only [Prod.fst,Prod.snd] at size marked color
  unfold markedTowerPhysicalEntryColorChoiceCount
  change selectionSize cell.elements (fun a => decide (marks a.val)=decide (marks (frame.entry slot.val)))=
    if row.2.2 then row.2.1 else row.1-row.2.1
  rw [color]
  have counted := marked_tower_original_ENTIRE_entry_color_population cell (fun a => marks a.val) row.2.2
  rw [cardinality_from_listing _ (subtypeListing cell (fun a => decide (marks a.val)=row.2.2)),selection_size_listing,
    size,marked] at counted
  exact counted


theorem marked_tower_numeric_root_ENTIRE_actual_fat_entry_choice_product :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod=
      (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  let forgotten : LabelIso {q : frame.quotient // markedTowerPhysicalChildSlots frame q}
      {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} := {
    forward := fun q => ⟨q.val,q.property.2⟩
    backward := fun q => ⟨q.val,marked_tower_physical_ENTIRE_fat_cell_nonroot frame q.val q.property,q.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  let names := (markedTowerNumericRootChildSlotLabels vertices header marks loop).trans forgotten
  have carried := weighted_product_relabel (finListing loop.children.length)
    (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) names
    (fun i => if (markedTowerNumericReturnedProfileRow loop i).2.2 then
      (markedTowerNumericReturnedProfileRow loop i).2.1 else
      (markedTowerNumericReturnedProfileRow loop i).1-(markedTowerNumericReturnedProfileRow loop i).2.1)
    (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)
    (fun i => (marked_tower_numeric_root_ENTIRE_actual_child_entry_choice vertices header marks loop i).symm)
  rw [←carried]
  unfold markedTowerNumericReturnedProfileRow
  rw [fr502_ordinal_row_map loop.children (fun row : MarkedTowerNumericChildRow => if row.2.2 then row.2.1 else row.1-row.2.1)]




/-- The actual root frame has exactly the integer-word naming factor. -/
theorem marked_tower_numeric_root_ENTIRE_physical_naming_factor_arithmetic :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    markedTowerPhysicalProfileNamingFactor vertices frame marks=
      Factorial loop.sing * Factorial loop.sigma * markedTowerReturnedArithmeticRowStabilizer loop := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  have headerPin : frame.entry frame.root=header :=
    marked_tower_numeric_root_ENTIRE_physical_entry_header vertices header marks loop
  have actual : markedTowerPhysicalProfileHistogram vertices frame marks=
      markedTowerNumericRootArithmeticProfileHistogram loop (decide (marks header)) := by
    unfold markedTowerPhysicalProfileHistogram markedTowerPhysicalSlotProfile
    rw [headerPin]
    exact marked_tower_numeric_root_ENTIRE_arithmetic_profile_realized vertices header marks loop
  have words : (frame.vertices.elements.map (markedTowerPhysicalSlotProfile vertices frame marks)).Perm
      (markedTowerRootArithmeticProfileWord loop (decide (marks header))) := by
    apply List.perm_iff_count.mpr
    intro tag
    exact (fr485_fiber_map_count frame.vertices (markedTowerPhysicalSlotProfile vertices frame marks) tag).symm.trans
      ((congrFun actual tag).trans
        (marked_tower_root_ENTIRE_arithmetic_histogram_word_count loop (decide (marks header)) tag))
  have factor := fr485_image_word_factor frame.vertices (markedTowerPhysicalSlotProfile vertices frame marks)
  change markedTowerPhysicalProfileNamingFactor vertices frame marks=_ at factor
  exact factor.trans ((fr485_bag_permutation words).trans
    (marked_tower_root_ENTIRE_arithmetic_profile_factorial_product loop (decide (marks header))))

/-- Exact allocation on the original physical root population, including ALL
    actual child entry colors and the root's unreserved plain population. -/
theorem marked_tower_numeric_root_ENTIRE_original_integer_row_allocation_factor :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    markedTowerPhysicalSlotAllocationFactor vertices frame marks=
      markedTowerNumericOrderedChildBinomialFactor
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        loop.sing loop.sigma loop.children *
      (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod := by
  dsimp only
  rw [marked_tower_physical_ENTIRE_allocation_color_multinomial_fat_entries,
    marked_tower_numeric_root_ENTIRE_original_integer_row_label_factor,
    marked_tower_numeric_root_ENTIRE_actual_fat_entry_choice_product]

noncomputable def markedTowerNumericRootOriginalBinomialRCensus : Nat :=
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  ((markedTowerNumericOrderedChildBinomialFactor
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length
      loop.sing loop.sigma loop.children *
      (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod) *
      markedTowerFiniteRootRKeyNumerator (2*vertices.elements.length) vertices frame marks) /
    (Factorial loop.sing * Factorial loop.sigma * markedTowerReturnedArithmeticRowStabilizer loop *
      Factorial loop.children.length)

/-- Both physical allocation and repeated-profile naming have now been
    derived from the integer rows, retaining the whole genuine R numerator. -/
theorem marked_tower_numeric_root_ENTIRE_original_R_census_binomial_factors :
    markedTowerNumericRootOriginalRCensus vertices header marks loop=
      markedTowerNumericRootOriginalBinomialRCensus vertices header marks loop := by
  unfold markedTowerNumericRootOriginalRCensus markedTowerNumericRootOriginalBinomialRCensus
  dsimp only
  rw [marked_tower_numeric_root_ENTIRE_original_integer_row_allocation_factor,
    marked_tower_numeric_root_ENTIRE_physical_naming_factor_arithmetic]

/-- Every independently supplied arithmetic word has the full original graph
    census, including all native R rows and independent compatible children. -/
theorem marked_tower_numeric_root_ENTIRE_original_graph_binomial_R_census :
    (markedTowerFiniteOriginalRootNumericProfileGraphListing vertices header marks
      (markedTowerNumericRootRealizedProfile vertices header marks loop)).elements.length=
        markedTowerNumericRootOriginalBinomialRCensus vertices header marks loop := by
  let physical := markedTowerNumericRootRealizedProfile vertices header marks loop
  rw [marked_tower_ENTIRE_original_root_numeric_profile_graph_census]
  have headerPin := marked_tower_numeric_root_ENTIRE_physical_entry_header vertices header marks loop
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  change frame.entry frame.root=header at headerPin
  have histogram : markedTowerPhysicalProfileHistogram vertices frame marks=physical.val := by
    unfold markedTowerPhysicalProfileHistogram markedTowerPhysicalSlotProfile
    rw [headerPin]
    exact marked_tower_numeric_root_ENTIRE_arithmetic_profile_realized vertices header marks loop
  have reference := marked_tower_finite_root_ENTIRE_numeric_profile_census_reference_independent
    (2*vertices.elements.length) vertices header marks physical frame headerPin histogram
  rw [←reference,←marked_tower_numeric_root_ENTIRE_original_R_census_binomial_factors]
  unfold markedTowerNumericRootOriginalRCensus
  dsimp only
  have children : selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)=loop.children.length := by
    exact marked_tower_numeric_root_ENTIRE_realized_child_count vertices header marks loop
  rw [children,marked_tower_finite_root_ENTIRE_R_numerator_ALL_key_indexing]

/-- Whole original graph counts, and hence the genuine binomial/R census,
    depend on the complete histogram rather than the ordered child spelling. -/
theorem marked_tower_numeric_root_ENTIRE_binomial_R_census_histogram_invariant
    (second : MarkedTowerNumericRootProfileLoop
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (same : markedTowerNumericRootArithmeticProfileHistogram loop (decide (marks header))=
      markedTowerNumericRootArithmeticProfileHistogram second (decide (marks header))) :
    markedTowerNumericRootOriginalBinomialRCensus vertices header marks loop=
      markedTowerNumericRootOriginalBinomialRCensus vertices header marks second := by
  have profiles : markedTowerNumericRootRealizedProfile vertices header marks loop=
      markedTowerNumericRootRealizedProfile vertices header marks second := Subtype.ext same
  exact (marked_tower_numeric_root_ENTIRE_original_graph_binomial_R_census vertices header marks loop).symm.trans
    ((congrArg (fun profile => (markedTowerFiniteOriginalRootNumericProfileGraphListing vertices header marks profile).elements.length)
      profiles).trans (marked_tower_numeric_root_ENTIRE_original_graph_binomial_R_census vertices header marks second))

/-- The complete ordered-row fiber expands the whole original root graph
    census by exactly J!, retaining the repeated-row stabilizer explicitly. -/
theorem marked_tower_original_root_ENTIRE_ordered_row_orbit_scaled_R_census :
    ((markedTowerRootArithmeticHistogramFiberListing loop (decide (marks header))).elements.map (fun other =>
      markedTowerNumericRootOriginalBinomialRCensus vertices header marks other.val *
        markedTowerReturnedArithmeticRowStabilizer loop)).sum=
      markedTowerNumericRootOriginalBinomialRCensus vertices header marks loop * Factorial loop.children.length := by
  have weights : ∀ other : MarkedTowerRootArithmeticHistogramFiber loop (decide (marks header)),
      markedTowerNumericRootOriginalBinomialRCensus vertices header marks other.val=
        markedTowerNumericRootOriginalBinomialRCensus vertices header marks loop :=
    fun other => marked_tower_numeric_root_ENTIRE_binomial_R_census_histogram_invariant
      vertices header marks other.val loop other.property
  calc
    _ = ((markedTowerRootArithmeticHistogramFiberListing loop (decide (marks header))).elements.map (fun _ =>
        markedTowerNumericRootOriginalBinomialRCensus vertices header marks loop *
          markedTowerReturnedArithmeticRowStabilizer loop)).sum := by
      apply congrArg List.sum
      exact List.map_congr_left (fun other _ => congrArg (fun n => n*markedTowerReturnedArithmeticRowStabilizer loop) (weights other))
    _ = _ := by
      rw [sum_map_constant,←Nat.mul_assoc,Nat.mul_comm _ (markedTowerNumericRootOriginalBinomialRCensus
        vertices header marks loop),Nat.mul_assoc,marked_tower_root_ENTIRE_arithmetic_histogram_fiber_scaled_count]

noncomputable def markedTowerOriginalRootOrderedRowOrbitRCensus : Nat :=
  ((markedTowerRootArithmeticHistogramFiberListing loop (decide (marks header))).elements.map (fun other =>
    markedTowerNumericRootOriginalBinomialRCensus vertices header marks other.val *
      markedTowerReturnedArithmeticRowStabilizer loop)).sum / Factorial loop.children.length

theorem marked_tower_original_root_ENTIRE_ordered_row_orbit_R_census :
    markedTowerOriginalRootOrderedRowOrbitRCensus vertices header marks loop=
      markedTowerNumericRootOriginalBinomialRCensus vertices header marks loop := by
  unfold markedTowerOriginalRootOrderedRowOrbitRCensus
  rw [marked_tower_original_root_ENTIRE_ordered_row_orbit_scaled_R_census,
    Nat.mul_div_cancel _ (factorial_positive _)]

noncomputable def markedTowerRootArithmeticOriginalNumerator : Nat :=
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  (markedTowerNumericOrderedChildBinomialFactor
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length
    loop.sing loop.sigma loop.children *
    (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod) *
      markedTowerFiniteRootRKeyNumerator (2*vertices.elements.length) vertices frame marks

/-- The integer numerator is an exact multiple of BOTH naming factors. This
    uses the independent whole physical allocation and accepted-child stocks,
    rather than inferring divisibility from a floored quotient. -/
theorem marked_tower_original_root_ENTIRE_arithmetic_numerator_scaled_count :
    markedTowerRootArithmeticOriginalNumerator vertices header marks loop=
      markedTowerNumericRootOriginalBinomialRCensus vertices header marks loop *
        (Factorial loop.sing * Factorial loop.sigma * markedTowerReturnedArithmeticRowStabilizer loop *
          Factorial loop.children.length) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  have actual : markedTowerRootArithmeticOriginalNumerator vertices header marks loop=
      markedTowerPhysicalSlotAllocationFactor vertices frame marks *
        markedTowerFiniteRootRKeyNumerator (2*vertices.elements.length) vertices frame marks := by
    unfold markedTowerRootArithmeticOriginalNumerator
    rw [marked_tower_numeric_root_ENTIRE_original_integer_row_allocation_factor]
  have names := marked_tower_numeric_root_ENTIRE_physical_naming_factor_arithmetic vertices header marks loop
  have arity := marked_tower_numeric_root_ENTIRE_realized_child_count vertices header marks loop
  change markedTowerPhysicalProfileNamingFactor vertices frame marks=_ at names
  change selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)=_ at arity
  have divides : (markedTowerPhysicalProfileNamingFactor vertices frame marks *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) ∣
      markedTowerRootArithmeticOriginalNumerator vertices header marks loop := by
    rw [actual,←marked_tower_physical_ENTIRE_profile_shape_naming_product,
      marked_tower_finite_root_ENTIRE_R_numerator_exact_child_naming_multiplicity]
    refine ⟨(markedTowerPhysicalProfileShapeListing vertices frame marks).elements.length *
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing (2*vertices.elements.length) vertices frame
        (frame.entry frame.root) marks none⟩,?_⟩
    have rearrange (a b c d : Nat) : (a*b)*(c*d)=(b*d)*(a*c) := by
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    exact rearrange _ _ _ _
  rw [names,arity] at divides
  exact (Nat.div_mul_cancel divides).symm

/-- An entire ordered-root term has no repeated-child stabilizer in its
    denominator; its cancellation is justified by the scaled original census. -/
noncomputable def markedTowerRootArithmeticOrderedRTerm : Nat :=
  markedTowerRootArithmeticOriginalNumerator vertices header marks loop /
    (Factorial loop.sing * Factorial loop.sigma * Factorial loop.children.length)

theorem marked_tower_original_root_ENTIRE_ordered_R_term_stabilizer_cancelled :
    markedTowerRootArithmeticOrderedRTerm vertices header marks loop=
      markedTowerNumericRootOriginalBinomialRCensus vertices header marks loop *
        markedTowerReturnedArithmeticRowStabilizer loop := by
  unfold markedTowerRootArithmeticOrderedRTerm
  have numerator := marked_tower_original_root_ENTIRE_arithmetic_numerator_scaled_count vertices header marks loop
  have regroup : markedTowerRootArithmeticOriginalNumerator vertices header marks loop=
      (markedTowerNumericRootOriginalBinomialRCensus vertices header marks loop *
        markedTowerReturnedArithmeticRowStabilizer loop) *
      (Factorial loop.sing * Factorial loop.sigma * Factorial loop.children.length) :=
    numerator.trans (by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm])
  rw [regroup,Nat.mul_div_cancel _ (Nat.mul_pos
    (Nat.mul_pos (factorial_positive _) (factorial_positive _)) (factorial_positive _))]

/-- ALL ordered child words are accumulated before the outer J! division. -/
noncomputable def markedTowerRootArithmeticCancelledOrbitRCensus : Nat :=
  ((markedTowerRootArithmeticHistogramFiberListing loop (decide (marks header))).elements.map (fun other =>
    markedTowerRootArithmeticOrderedRTerm vertices header marks other.val)).sum / Factorial loop.children.length

theorem marked_tower_original_root_ENTIRE_cancelled_ordered_row_orbit_R_census :
    markedTowerRootArithmeticCancelledOrbitRCensus vertices header marks loop=
      markedTowerNumericRootOriginalBinomialRCensus vertices header marks loop := by
  have terms : ∀ other : MarkedTowerRootArithmeticHistogramFiber loop (decide (marks header)),
      markedTowerRootArithmeticOrderedRTerm vertices header marks other.val=
      markedTowerNumericRootOriginalBinomialRCensus vertices header marks other.val *
        markedTowerReturnedArithmeticRowStabilizer loop := by
    intro other
    have stabilizer := marked_tower_root_ENTIRE_arithmetic_row_stabilizer_histogram
      other.val loop (decide (marks header)) other.property
    exact (marked_tower_original_root_ENTIRE_ordered_R_term_stabilizer_cancelled vertices header marks other.val).trans
      (congrArg (fun n => markedTowerNumericRootOriginalBinomialRCensus vertices header marks other.val*n) stabilizer)
  unfold markedTowerRootArithmeticCancelledOrbitRCensus
  have sums := congrArg List.sum (List.map_congr_left (fun other _ => terms other)
    (l := (markedTowerRootArithmeticHistogramFiberListing loop (decide (marks header))).elements))
  exact (congrArg (fun n => n / Factorial loop.children.length) sums).trans
    (marked_tower_original_root_ENTIRE_ordered_row_orbit_R_census vertices header marks loop)

omit loop in
/-- ENTIRE original root graphs over ALL independently bounded arithmetic
    profiles, now with literal binomial/entry factors and every naming
    denominator derived from actual physical populations. -/
theorem marked_tower_original_root_ENTIRE_ALL_arithmetic_profiles_binomial_R_census :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      ((markedTowerRootArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (decide (marks header))).elements.map (fun profile =>
        markedTowerNumericRootOriginalBinomialRCensus vertices header marks
          (markedTowerIndependentRootArithmeticProfileLoop vertices header marks profile))).sum := by
  rw [marked_tower_original_root_ENTIRE_ALL_independent_arithmetic_profiles_R_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact marked_tower_numeric_root_ENTIRE_original_R_census_binomial_factors vertices header marks
    (markedTowerIndependentRootArithmeticProfileLoop vertices header marks profile)

omit loop in
/-- ENTIRE original graphs after genuine repeated-profile cancellation and
    ALL independent ordered-root words before each exact outer J! division. -/
theorem marked_tower_original_root_ENTIRE_ALL_cancelled_ordered_arithmetic_R_census :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      ((markedTowerRootArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (decide (marks header))).elements.map (fun profile =>
        markedTowerRootArithmeticCancelledOrbitRCensus vertices header marks
          (markedTowerIndependentRootArithmeticProfileLoop vertices header marks profile))).sum := by
  rw [marked_tower_original_root_ENTIRE_ALL_arithmetic_profiles_binomial_R_census]
  apply congrArg List.sum
  exact List.map_congr_left (fun profile _ =>
    (marked_tower_original_root_ENTIRE_cancelled_ordered_row_orbit_R_census vertices header marks
      (markedTowerIndependentRootArithmeticProfileLoop vertices header marks profile)).symm)

end RootArithmeticFactors
end ReducibleFlow.Formal

/-! FR503: whole root fixed-index physical census and literal ordered-row groups. -/

namespace ReducibleFlow.Formal
open Classical
universe u

section RootFixedIndex
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame)

/-- The FULL keys partition one fixed indexing of the actual accepted physical
    stock. These maps keep the complete recursive children and source columns. -/
noncomputable def markedTowerFiniteRootFixedIndexPhysicalLabels :
    LabelIso
      (Sigma (fun key : MarkedTowerFiniteNativeFullKey frame =>
        TagFiber (fun node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks none //
          MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame (frame.entry frame.root) marks none node} =>
            levelActualNamedChildInputKey frame.vertices indexing node.val.fst) key))
      {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks none //
        MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame (frame.entry frame.root) marks none contents} := by
  let nodes := markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices frame (frame.entry frame.root) marks none
  refine ⟨(fun data => nodes.backward data.snd.val),
    (fun physical => ⟨levelActualNamedChildInputKey frame.vertices indexing (nodes.forward physical).val.fst,
      ⟨nodes.forward physical,rfl⟩⟩),?_,?_⟩
  · rintro ⟨key,⟨node,same⟩⟩
    dsimp only
    rw [nodes.right_inverse]
    cases same
    rfl
  · intro physical
    exact nodes.left_inverse physical

theorem marked_tower_finite_root_ENTIRE_fixed_index_ALL_key_physical_count :
    ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
        (markedTowerFiniteNativeRecursiveFULLKeyFiberListing fuel vertices frame (frame.entry frame.root)
          marks none indexing key).elements.length)).sum=
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame
        (frame.entry frame.root) marks none⟩ := by
  let nodes := markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices frame (frame.entry frame.root) marks none
  have partition := tag_fiber_size_sum
    (markedTowerFiniteNativeCompatibleRecursiveNodeListing fuel vertices frame (frame.entry frame.root) marks none)
    (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
    (fun node => levelActualNamedChildInputKey frame.vertices indexing node.val.fst)
  have transfer := bijection_listing_length
    (markedTowerFiniteNativeCompatibleRecursiveNodeListing fuel vertices frame (frame.entry frame.root) marks none)
    (markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame (frame.entry frame.root) marks none)
    nodes.backward nodes.forward nodes.right_inverse nodes.left_inverse
  exact partition.trans (transfer.trans (cardinality_from_listing _ _).symm)

noncomputable def markedTowerFiniteRootFixedIndexRCoefficient : Nat :=
  ((levelRootNativeSparseTable frame.vertices.elements.length
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))
    (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))).map (fun entry =>
      entry.2 * (markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing
        (markedTowerRootDegreeFULLKey entry.1)).toNat)).sum

public theorem fr503_nat_scale_toNat (n : Nat) (z : Int) : ((n : Int)*z).toNat=n*z.toNat := by
  cases z with
  | ofNat k =>
    change ((n : Int)*(k : Int)).toNat=n*k
    rw [←Int.natCast_mul,Int.toNat_natCast]
  | negSucc k =>
    change ((n : Int)*(-(k+1 : Nat) : Int)).toNat=n*0
    rw [Int.mul_neg,←Int.natCast_mul,Int.toNat_neg_natCast,Nat.mul_zero]

/-- A fixed-index sparse R coefficient counts the ENTIRE accepted physical
    stock; no factorial, histogram restriction or child grammar is supplied. -/
theorem marked_tower_finite_root_ENTIRE_fixed_index_R_physical_census :
    let labels := markedTowerFiniteRootFixedIndexPhysicalLabels fuel vertices frame marks indexing
    (∀ data,labels.backward (labels.forward data)=data) ∧
    (∀ physical,labels.forward (labels.backward physical)=physical) ∧
    markedTowerFiniteRootFixedIndexRCoefficient fuel vertices frame marks indexing=
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame
        (frame.entry frame.root) marks none⟩ := by
  refine ⟨LabelIso.left_inverse _,LabelIso.right_inverse _,?_⟩
  have nonempty : frame.vertices.elements.length≠0 := by
    have positive := finite_listing_positive frame.vertices frame.root
    omega
  unfold markedTowerFiniteRootFixedIndexRCoefficient
  rw [marked_tower_root_ENTIRE_sparse_R_weighted_table _ _ _
    (fun degrees => (markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing
      (markedTowerRootDegreeFULLKey degrees)).toNat)]
  rw [←marked_tower_root_ENTIRE_FULL_key_weighted_R_table _ _ _ nonempty
    (fun key => (markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing key).toNat)]
  have weights : ∀ key : MarkedTowerFiniteNativeFullKey frame,
      levelRefinedNativeNamedChildCoefficient (frame.vertices.elements.length-1)
        (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
        (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) false key.1 key.2.val *
        (markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing key).toNat=
      (markedTowerFiniteNativeRecursiveFULLKeyFiberListing fuel vertices frame (frame.entry frame.root)
        marks none indexing key).elements.length := by
    intro key
    have counted := marked_tower_finite_root_ENTIRE_recursive_FULL_key_native_scalar_census
      fuel vertices frame marks (frame.entry frame.root) rfl indexing key
    exact ((congrArg Int.toNat counted).trans (fr503_nat_scale_toNat _ _)).symm
  exact (congrArg List.sum (List.map_congr_left (fun key _ => weights key))).trans
    (marked_tower_finite_root_ENTIRE_fixed_index_ALL_key_physical_count fuel vertices frame marks indexing)

/-- ALL indexings contribute exactly J! copies of any one fixed-index R
    coefficient, proved through the two actual physical stock maps. -/
theorem marked_tower_finite_root_ENTIRE_ALL_indexings_fixed_index_R_factorial :
    markedTowerFiniteRootRKeyNumerator fuel vertices frame marks=
      markedTowerFiniteRootFixedIndexRCoefficient fuel vertices frame marks indexing *
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) := by
  rw [marked_tower_finite_root_ENTIRE_R_numerator_exact_child_naming_multiplicity,
    (marked_tower_finite_root_ENTIRE_fixed_index_R_physical_census fuel vertices frame marks indexing).2.2]

end RootFixedIndex

/-- Root ordered label choices have no reserved fresh-return vertex. -/
def markedTowerNumericRootOrderedLabelFactor {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) : Nat :=
  Binomial plain loop.sing *
    numericSequentialMultinomial (plain-loop.sing) (loop.children.map (fun row => row.1-row.2.1)) *
    (Binomial marks loop.sigma *
      numericSequentialMultinomial (marks-loop.sigma) (loop.children.map (fun row => row.2.1))) *
    (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod

theorem marked_tower_root_ENTIRE_ordered_label_factor_scaled {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) :
    markedTowerNumericOrderedChildBinomialFactor plain marks loop.sing loop.sigma loop.children *
      (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod=
    markedTowerNumericRootOrderedLabelFactor loop * (Factorial loop.sing * Factorial loop.sigma) := by
  unfold markedTowerNumericOrderedChildBinomialFactor markedTowerNumericRootOrderedLabelFactor
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

section RootArithmeticFixedIndex
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
variable (loop : MarkedTowerNumericRootProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

noncomputable def markedTowerRootArithmeticFixedIndexRTerm : Nat :=
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  markedTowerNumericRootOrderedLabelFactor loop *
    markedTowerFiniteRootFixedIndexRCoefficient (2*vertices.elements.length) vertices frame marks
      (markedTowerNumericRootChildIndexing vertices header marks loop)

/-- Every ordered root term now has direct binomial/entry factors and one
    genuine R coefficient, without inner naming or child-index divisions. -/
theorem marked_tower_original_root_ENTIRE_ordered_R_term_fixed_index_binomial :
    markedTowerRootArithmeticOrderedRTerm vertices header marks loop=
      markedTowerRootArithmeticFixedIndexRTerm vertices header marks loop := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  let indexing := markedTowerNumericRootChildIndexing vertices header marks loop
  have coefficient := marked_tower_finite_root_ENTIRE_ALL_indexings_fixed_index_R_factorial
    (2*vertices.elements.length) vertices frame marks indexing
  have arity := marked_tower_numeric_root_ENTIRE_realized_child_count vertices header marks loop
  rw [arity] at coefficient
  unfold markedTowerRootArithmeticOrderedRTerm markedTowerRootArithmeticOriginalNumerator
    markedTowerRootArithmeticFixedIndexRTerm
  dsimp only
  rw [marked_tower_root_ENTIRE_ordered_label_factor_scaled]
  have swapped := congrArg (fun n : Nat =>
    (markedTowerNumericRootOrderedLabelFactor loop * (Factorial loop.sing * Factorial loop.sigma)) * n /
      (Factorial loop.sing * Factorial loop.sigma * Factorial loop.children.length)) coefficient
  refine swapped.trans ?_
  have regroup (a b c d : Nat) : (a*b)*(c*d)=(a*c)*(b*d) := by ac_rfl
  rw [regroup,Nat.mul_div_cancel _ (Nat.mul_pos
    (Nat.mul_pos (factorial_positive _) (factorial_positive _)) (factorial_positive _))]

noncomputable def markedTowerRootArithmeticFixedIndexOrbitRCensus : Nat :=
  ((markedTowerRootArithmeticHistogramFiberListing loop (decide (marks header))).elements.map (fun other =>
    markedTowerRootArithmeticFixedIndexRTerm vertices header marks other.val)).sum / Factorial loop.children.length

theorem marked_tower_original_root_ENTIRE_fixed_index_ordered_row_orbit_R_census :
    (markedTowerFiniteOriginalRootNumericProfileGraphListing vertices header marks
      (markedTowerNumericRootRealizedProfile vertices header marks loop)).elements.length=
      markedTowerRootArithmeticFixedIndexOrbitRCensus vertices header marks loop := by
  rw [marked_tower_numeric_root_ENTIRE_original_graph_binomial_R_census,
    ←marked_tower_original_root_ENTIRE_cancelled_ordered_row_orbit_R_census]
  unfold markedTowerRootArithmeticCancelledOrbitRCensus markedTowerRootArithmeticFixedIndexOrbitRCensus
  apply congrArg (fun n => n / Factorial loop.children.length)
  apply congrArg List.sum
  exact List.map_congr_left (fun other _ =>
    marked_tower_original_root_ENTIRE_ordered_R_term_fixed_index_binomial vertices header marks other.val)

omit loop in
/-- ENTIRE original root graphs, over ALL independently bounded arithmetic
    histograms and ordered words, with fixed-index R and only the outer J!. -/
theorem marked_tower_original_root_ENTIRE_ALL_fixed_index_ordered_arithmetic_R_census :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      ((markedTowerRootArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (decide (marks header))).elements.map (fun profile =>
        markedTowerRootArithmeticFixedIndexOrbitRCensus vertices header marks
          (markedTowerIndependentRootArithmeticProfileLoop vertices header marks profile))).sum := by
  rw [marked_tower_original_root_ENTIRE_ALL_cancelled_ordered_arithmetic_R_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  let arithmetic := markedTowerIndependentRootArithmeticProfileLoop vertices header marks profile
  exact (marked_tower_original_root_ENTIRE_cancelled_ordered_row_orbit_R_census vertices header marks arithmetic).trans
    ((marked_tower_numeric_root_ENTIRE_original_graph_binomial_R_census vertices header marks arithmetic).symm.trans
      (marked_tower_original_root_ENTIRE_fixed_index_ordered_row_orbit_R_census vertices header marks arithmetic))


theorem marked_tower_numeric_root_ENTIRE_fat_mark_guard_iff_child_positive :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) ↔
      ∀ row ∈ loop.children,0<row.2.1 := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  let labels := markedTowerNumericRootChildSlotLabels vertices header marks loop
  constructor
  · intro populated row included
    obtain ⟨k,bounded,same⟩ := List.mem_iff_getElem.mp included
    let i : Fin loop.children.length := ⟨k,bounded⟩
    let slot := labels.forward i
    let cell := subtypeListing vertices (fun a => frame.owner a=slot.val)
    have count : selectionSize cell.elements (fun a => marks a.val)=
        (markedTowerNumericReturnedProfileRow loop i).2.1 :=
      congrArg (fun row : MarkedTowerNumericChildRow => row.2.1)
        (marked_tower_numeric_root_ENTIRE_entry_shape_child_row_coordinates
          vertices header marks loop i)
    obtain ⟨a,marked,owned⟩ := populated slot.val slot.property.2
    have positive := (selection_size_positive_iff_exists cell (fun a => marks a.val)).mpr
      ⟨⟨a,owned⟩,marked⟩
    rw [count] at positive
    exact (congrArg (fun row : MarkedTowerNumericChildRow => 0<row.2.1) same) ▸ positive
  · intro positive q fat
    have nonroot : q≠frame.root := by
      intro same
      obtain ⟨a,b,aa,bb,different⟩ := fat
      rw [same] at aa bb
      exact different ((frame.singletonRoot a aa).trans (frame.singletonRoot b bb).symm)
    let slot : {q : frame.quotient // markedTowerPhysicalChildSlots frame q} := ⟨q,nonroot,fat⟩
    let i := labels.backward slot
    have coordinate : (labels.forward i).val=q := congrArg Subtype.val (labels.right_inverse slot)
    let cell := subtypeListing vertices (fun a => frame.owner a=(labels.forward i).val)
    have count : selectionSize cell.elements (fun a => marks a.val)=
        (markedTowerNumericReturnedProfileRow loop i).2.1 :=
      congrArg (fun row : MarkedTowerNumericChildRow => row.2.1)
        (marked_tower_numeric_root_ENTIRE_entry_shape_child_row_coordinates
          vertices header marks loop i)
    have hit : 0<selectionSize cell.elements (fun a => marks a.val) :=
      count ▸ positive (markedTowerNumericReturnedProfileRow loop i) (List.getElem_mem i.isLt)
    obtain ⟨a,marked⟩ := (selection_size_positive_iff_exists cell (fun a => marks a.val)).mp hit
    exact ⟨a.val,marked,a.property.trans coordinate⟩

theorem marked_tower_original_root_ENTIRE_zero_mark_fat_child_fixed_index_R_coefficient
    (absent : ∃ row ∈ loop.children,row.2.1=0) (fuel : Nat) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    ∀ indexing : MarkedTowerFiniteNativeChildIndexing frame,
      markedTowerFiniteRootFixedIndexRCoefficient fuel vertices frame marks indexing=0 := by
  intro frame indexing
  rw [(marked_tower_finite_root_ENTIRE_fixed_index_R_physical_census fuel vertices frame marks indexing).2.2]
  apply cardinality_empty
  intro physical
  let labels := markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices frame (frame.entry frame.root) marks none
  have populated := marked_tower_finite_ENTIRE_compatible_node_derives_fat_mark_population
    fuel vertices frame (frame.entry frame.root) marks none (labels.forward physical)
  have positive := (marked_tower_numeric_root_ENTIRE_fat_mark_guard_iff_child_positive
    vertices header marks loop).mp populated
  obtain ⟨row,member,zero⟩ := absent
  have hit := positive row member
  omega

theorem marked_tower_original_root_ENTIRE_zero_mark_fat_child_ordered_R_term
    (absent : ∃ row ∈ loop.children,row.2.1=0) :
    markedTowerRootArithmeticFixedIndexRTerm vertices header marks loop=0 := by
  unfold markedTowerRootArithmeticFixedIndexRTerm
  dsimp only
  rw [marked_tower_original_root_ENTIRE_zero_mark_fat_child_fixed_index_R_coefficient
    vertices header marks loop absent,Nat.mul_zero]

end RootArithmeticFixedIndex



public theorem fr503_root_profile_weight_fiber {plain marks : Nat} {rootColor : Bool}
    (profile : MarkedTowerRootArithmeticProfiles plain marks rootColor)
    (weight : MarkedTowerNumericRootProfileLoop plain marks → Nat) :
    ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
      if finiteTagImageTag (fun word : MarkedTowerNumericRootProfileLoop plain marks =>
        markedTowerNumericRootArithmeticProfileHistogram word rootColor) loop=profile then weight loop else 0)).sum=
    ((markedTowerRootArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements.map
      (fun other => weight other.val)).sum := by
  have guards : ∀ loop : MarkedTowerNumericRootProfileLoop plain marks,
      finiteTagImageTag (fun word : MarkedTowerNumericRootProfileLoop plain marks =>
        markedTowerNumericRootArithmeticProfileHistogram word rootColor) loop=profile ↔
      markedTowerNumericRootArithmeticProfileHistogram loop rootColor=
        markedTowerNumericRootArithmeticProfileHistogram (Classical.choose profile.property) rootColor := by
    intro loop
    exact ⟨fun same => (congrArg Subtype.val same).trans (Classical.choose_spec profile.property).symm,
      fun same => Subtype.ext (same.trans (Classical.choose_spec profile.property))⟩
  have changed :
      ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
        if finiteTagImageTag (fun word : MarkedTowerNumericRootProfileLoop plain marks =>
          markedTowerNumericRootArithmeticProfileHistogram word rootColor) loop=profile then weight loop else 0)).sum=
      ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
        if markedTowerNumericRootArithmeticProfileHistogram loop rootColor=
          markedTowerNumericRootArithmeticProfileHistogram (Classical.choose profile.property) rootColor then weight loop else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro loop _
    exact ite_cond_congr (propext (guards loop))
  exact changed.trans (weighted_subtype_sum (markedTowerRootArithmeticLoopListing plain marks)
    (fun loop => markedTowerNumericRootArithmeticProfileHistogram loop rootColor=
      markedTowerNumericRootArithmeticProfileHistogram (Classical.choose profile.property) rootColor) weight).symm

public theorem fr503_root_invariant_group {plain marks : Nat} (rootColor : Bool)
    (select : MarkedTowerNumericRootProfileLoop plain marks → Prop)
    (invariant : ∀ first second,
      markedTowerNumericRootArithmeticProfileHistogram first rootColor=
        markedTowerNumericRootArithmeticProfileHistogram second rootColor →
      (select first ↔ select second)) (weight : MarkedTowerNumericRootProfileLoop plain marks → Nat) :
    ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
      if select loop then weight loop else 0)).sum=
    ((markedTowerRootArithmeticProfilesListing plain marks rootColor).elements.map (fun profile =>
      if select (Classical.choose profile.property) then
        ((markedTowerRootArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements.map
          (fun other => weight other.val)).sum else 0)).sum := by
  have grouped := fr489_sum_tag_nat (markedTowerRootArithmeticLoopListing plain marks).elements
    (markedTowerRootArithmeticProfilesListing plain marks rootColor)
    (finiteTagImageTag (fun loop : MarkedTowerNumericRootProfileLoop plain marks =>
      markedTowerNumericRootArithmeticProfileHistogram loop rootColor))
    (fun loop => if select loop then weight loop else 0)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  have fiber := fr503_root_profile_weight_fiber profile (fun loop => if select loop then weight loop else 0)
  refine (Eq.trans ?_ fiber).trans ?_
  · apply congrArg List.sum
    apply List.map_congr_left
    intro loop _
    exact ite_cond_congr rfl
  · have guards : ∀ other : MarkedTowerRootArithmeticHistogramFiber (Classical.choose profile.property) rootColor,
        select other.val ↔ select (Classical.choose profile.property) :=
      fun other => invariant _ _ other.property
    by_cases selected : select (Classical.choose profile.property)
    · rw [ite_eq_left selected]
      apply congrArg List.sum
      exact List.map_congr_left (fun other _ => by rw [ite_eq_left ((guards other).mpr selected)])
    · rw [ite_eq_right selected]
      have weights :
          ((markedTowerRootArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements.map
            (fun other => if select other.val then weight other.val else 0)).sum=
          ((markedTowerRootArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements.map
            (fun _ => (0 : Nat))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro other _
        rw [ite_eq_right (fun hit => selected ((guards other).mp hit))]
      exact weights.trans (sum_map_zero_weights _)

public theorem fr503_root_dimension_invariant {plain marks : Nat} (rootColor : Bool) (sigma j sing : Nat)
    (first second : MarkedTowerNumericRootProfileLoop plain marks)
    (same : markedTowerNumericRootArithmeticProfileHistogram first rootColor=
      markedTowerNumericRootArithmeticProfileHistogram second rootColor) :
    MarkedTowerReturnedNumericDimensionSelect sigma j sing first ↔
      MarkedTowerReturnedNumericDimensionSelect sigma j sing second := by
  have data := (marked_tower_root_ENTIRE_arithmetic_histogram_iff_child_row_permutation first second rootColor).mp same
  unfold MarkedTowerReturnedNumericDimensionSelect
  rw [data.1,data.2.1,data.2.2.length_eq]

public noncomputable def fr503_root_raw_weight (plain marks : Nat)
    (weight : MarkedTowerNumericRootProfileLoop plain marks → Nat)
    (code : Nat×Nat×List MarkedTowerNumericChildRow) : Nat :=
  if valid : MarkedTowerRootArithmeticLoopCandidateValid plain marks code then
    weight (markedTowerRootArithmeticLoopFromRaw ⟨code,valid⟩) else 0

public theorem fr503_root_dimension_raw_sum (plain marks sigma j sing : Nat) (weight : MarkedTowerNumericRootProfileLoop plain marks → Nat) :
    ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
      if MarkedTowerReturnedNumericDimensionSelect sigma j sing loop then weight loop else 0)).sum=
      ((markedTowerReturnedArithmeticLoopCandidates plain marks).map (fun code =>
        if code.2.1=sigma ∧ code.2.2.length=j ∧ code.1=sing then
          fr503_root_raw_weight plain marks weight code else 0)).sum := by
  simp only [markedTowerRootArithmeticLoopListing,List.map_map]
  have selected := fr489_selected_weight (markedTowerReturnedArithmeticLoopCandidates plain marks)
    (MarkedTowerRootArithmeticLoopCandidateValid plain marks)
    (fun raw => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (markedTowerRootArithmeticLoopFromRaw raw) then
      weight (markedTowerRootArithmeticLoopFromRaw raw) else 0)
  refine selected.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  by_cases valid : MarkedTowerRootArithmeticLoopCandidateValid plain marks code
  · simp only [dite_eq_left valid,fr503_root_raw_weight,
      MarkedTowerReturnedNumericDimensionSelect,markedTowerRootArithmeticLoopFromRaw]
    exact ite_cond_congr rfl
  · simp only [dite_eq_right valid,fr503_root_raw_weight]
    simp only [ite_self]

public theorem fr503_root_dimension_literal_rows
    (plain marks sigma j sing : Nat) (weight : MarkedTowerNumericRootProfileLoop plain marks → Nat)
    (sigmaBound : sigma<marks+1) (arityBound : j<plain+marks+1) (singBound : sing<plain+1) :
    ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
      if MarkedTowerReturnedNumericDimensionSelect sigma j sing loop then weight loop else 0)).sum=
      ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) j).map (fun rows =>
        fr503_root_raw_weight plain marks weight (sing,sigma,rows))).sum := by
  rw [fr503_root_dimension_raw_sum]
  simp only [markedTowerReturnedArithmeticLoopCandidates,flat_map_weight_sum,List.map_map,Function.comp_def]
  have rows : ∀ s σ a,
      ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) a).map (fun word =>
        if σ=sigma ∧ word.length=j ∧ s=sing then
          fr503_root_raw_weight plain marks weight (s,σ,word) else 0)).sum=
      if s=sing then if σ=sigma then if a=j then
        ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) j).map (fun rows =>
        fr503_root_raw_weight plain marks weight (sing,sigma,rows))).sum else 0 else 0 else 0 := by
    intro s σ a
    by_cases hs : s=sing
    · subst s
      by_cases hσ : σ=sigma
      · subst σ
        by_cases ha : a=j
        · subst a
          simp only [eq_self,ite_true,true_and,and_true]
          apply congrArg List.sum
          apply List.map_congr_left
          intro word member
          simp only [fixed_word_candidates_length member,eq_self,ite_true]
        · rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_right ha]
          have weights :
              ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) a).map (fun word =>
                if sigma=sigma ∧ word.length=j ∧ sing=sing then
                  fr503_root_raw_weight plain marks weight (sing,sigma,word) else 0)).sum=
              ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) a).map (fun _ => (0 : Nat))).sum := by
            apply congrArg List.sum
            apply List.map_congr_left
            intro word member
            exact ite_eq_right (fun hit => ha ((fixed_word_candidates_length member).symm.trans hit.2.1))
          exact weights.trans (sum_map_zero_weights _)
      · rw [ite_eq_left rfl,ite_eq_right hσ]
        exact (congrArg List.sum (List.map_congr_left (fun _ _ =>
          ite_eq_right (fun hit => hσ hit.1)))).trans (sum_map_zero_weights _)
    · rw [ite_eq_right hs]
      exact (congrArg List.sum (List.map_congr_left (fun _ _ =>
        ite_eq_right (fun hit => hs hit.2.2)))).trans (sum_map_zero_weights _)
  have outer : ∀ s,
      ((List.range (marks+1)).map (fun σ =>
        ((List.range (plain+marks+1)).map (fun a =>
          ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) a).map (fun word =>
            if σ=sigma ∧ word.length=j ∧ s=sing then
              fr503_root_raw_weight plain marks weight (s,σ,word) else 0)).sum)).sum)).sum=
      if s=sing then ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) j).map (fun rows =>
        fr503_root_raw_weight plain marks weight (sing,sigma,rows))).sum else 0 := by
    intro s
    simp only [rows]
    by_cases hs : s=sing
    · simp only [ite_eq_left hs]
      have inner : ∀ σ,
          ((List.range (plain+marks+1)).map (fun a => if σ=sigma then if a=j then
            ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) j).map (fun rows =>
        fr503_root_raw_weight plain marks weight (sing,sigma,rows))).sum else 0 else 0)).sum=
          if σ=sigma then ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) j).map (fun rows =>
        fr503_root_raw_weight plain marks weight (sing,sigma,rows))).sum else 0 := by
        intro σ
        by_cases hit : σ=sigma
        · simp only [ite_eq_left hit]
          exact fr489_range_single _ _ arityBound _
        · simp only [ite_eq_right hit]
          exact sum_map_zero_weights _
      simp only [inner]
      exact fr489_range_single _ _ sigmaBound _
    · simp only [ite_eq_right hs]
      simp only [sum_map_zero_weights]
  simp only [outer]
  exact fr489_range_single _ _ singBound _

section WholeRootDimensionGroups
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)

/-- Every admissible ordered child word contributes to its literal sigma/J/sing
    group. The R coefficient still uses the complete independent physical stock. -/
noncomputable def markedTowerRootArithmeticDimensionNumerator (sigma j sing : Nat) : Nat :=
  ((markedTowerRootArithmeticLoopListing
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length).elements.map (fun loop =>
      if MarkedTowerReturnedNumericDimensionSelect sigma j sing loop then
        markedTowerRootArithmeticFixedIndexRTerm vertices header marks loop else 0)).sum

noncomputable def markedTowerRootArithmeticDimensionGraphCensus (sigma j sing : Nat) : Nat :=
  ((markedTowerRootArithmeticProfilesListing
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
    (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
      markedTowerNumericRootOriginalBinomialRCensus vertices header marks (Classical.choose profile.property) else 0)).sum

/-- Every literal root group is an exact J! multiple through the ENTIRE
    original graph census. Division is after ALL ordered words and R rows. -/
theorem marked_tower_original_root_ENTIRE_dimension_R_group_scaled (sigma j sing : Nat) :
    markedTowerRootArithmeticDimensionNumerator vertices header marks sigma j sing=
      markedTowerRootArithmeticDimensionGraphCensus vertices header marks sigma j sing * Factorial j := by
  have grouped := fr503_root_invariant_group (decide (marks header))
    (plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length)
    (marks := (markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (MarkedTowerReturnedNumericDimensionSelect sigma j sing)
    (fr503_root_dimension_invariant (decide (marks header)) sigma j sing)
    (markedTowerRootArithmeticFixedIndexRTerm vertices header marks)
  refine grouped.trans ?_
  have weights : ∀ profile : MarkedTowerRootArithmeticProfiles
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)),
      (if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
        ((markedTowerRootArithmeticHistogramFiberListing (Classical.choose profile.property) (decide (marks header))).elements.map
          (fun other => markedTowerRootArithmeticFixedIndexRTerm vertices header marks other.val)).sum else 0)=
      (if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
        markedTowerNumericRootOriginalBinomialRCensus vertices header marks (Classical.choose profile.property) else 0)*Factorial j := by
    intro profile
    let word := Classical.choose profile.property
    by_cases selected : MarkedTowerReturnedNumericDimensionSelect sigma j sing word
    · rw [ite_eq_left selected,ite_eq_left selected]
      have terms :
          ((markedTowerRootArithmeticHistogramFiberListing word (decide (marks header))).elements.map
            (fun other => markedTowerRootArithmeticFixedIndexRTerm vertices header marks other.val)).sum=
          ((markedTowerRootArithmeticHistogramFiberListing word (decide (marks header))).elements.map
            (fun other => markedTowerNumericRootOriginalBinomialRCensus vertices header marks other.val *
              markedTowerReturnedArithmeticRowStabilizer word)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro other _
        have term := (marked_tower_original_root_ENTIRE_ordered_R_term_fixed_index_binomial
          vertices header marks other.val).symm.trans
          (marked_tower_original_root_ENTIRE_ordered_R_term_stabilizer_cancelled vertices header marks other.val)
        rw [marked_tower_root_ENTIRE_arithmetic_row_stabilizer_histogram
          other.val word (decide (marks header)) other.property] at term
        exact term
      exact terms.trans ((marked_tower_original_root_ENTIRE_ordered_row_orbit_scaled_R_census
        vertices header marks word).trans (congrArg
          (fun n => markedTowerNumericRootOriginalBinomialRCensus vertices header marks word * Factorial n) selected.2.1))
    · rw [ite_eq_right selected,ite_eq_right selected,Nat.zero_mul]
  exact (congrArg List.sum (List.map_congr_left (fun profile _ => weights profile))).trans
    (sum_map_mul_right_nat _ (Factorial j) _)

theorem marked_tower_original_root_ENTIRE_dimension_R_group_divmod (sigma j sing : Nat) :
    let acc := markedTowerRootArithmeticDimensionNumerator vertices header marks sigma j sing
    acc % Factorial j=0 ∧ acc / Factorial j=
      markedTowerRootArithmeticDimensionGraphCensus vertices header marks sigma j sing := by
  dsimp only
  rw [marked_tower_original_root_ENTIRE_dimension_R_group_scaled]
  exact ⟨Nat.mul_mod_left _ _,Nat.mul_div_cancel _ (factorial_positive _)⟩

/-- Root sigma/J/sing accumulation with its exact physical R child evaluator.
    Identifying that evaluator with depth-one W production remains separate. -/
noncomputable def markedTowerRootArithmeticGroupedPhysicalRCensus : Nat :=
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (plain+proper+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        markedTowerRootArithmeticDimensionNumerator vertices header marks sigma j sing / Factorial j)).sum)).sum)).sum

/-- ALL original graphs are counted by the literal bounded root dimension
    groups. Each group's full ordered child population precedes its division. -/
theorem marked_tower_original_root_ENTIRE_ALL_sigma_J_sing_physical_R_census :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      markedTowerRootArithmeticGroupedPhysicalRCensus vertices header marks := by
  rw [marked_tower_original_root_ENTIRE_ALL_arithmetic_profiles_binomial_R_census]
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  let profiles := (markedTowerRootArithmeticProfilesListing plain proper (decide (marks header))).elements
  let weight := fun profile : MarkedTowerRootArithmeticProfiles plain proper (decide (marks header)) =>
    markedTowerNumericRootOriginalBinomialRCensus vertices header marks (Classical.choose profile.property)
  have bounds : ∀ profile ∈ profiles,
      (Classical.choose profile.property).sigma<proper+1 ∧
      (Classical.choose profile.property).children.length<plain+proper+1 ∧
      (Classical.choose profile.property).sing<plain+1 := by
    intro profile _
    have bounded := marked_tower_root_ENTIRE_arithmetic_loop_bounds (Classical.choose profile.property)
    exact ⟨by omega,by omega,by omega⟩
  have first := fr489_bounded_group_nat profiles (proper+1)
    (fun profile => (Classical.choose profile.property).sigma)
    (fun profile member => (bounds profile member).1) weight
  refine first.trans ?_
  unfold markedTowerRootArithmeticGroupedPhysicalRCensus
  dsimp only
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma _
  have second := fr489_bounded_group_nat profiles (plain+proper+1)
    (fun profile => (Classical.choose profile.property).children.length)
    (fun profile member => (bounds profile member).2.1)
    (fun profile => if (Classical.choose profile.property).sigma=sigma then weight profile else 0)
  refine second.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  have third := fr489_bounded_group_nat profiles (plain+1)
    (fun profile => (Classical.choose profile.property).sing)
    (fun profile member => (bounds profile member).2.2)
    (fun profile => if (Classical.choose profile.property).children.length=j then
      if (Classical.choose profile.property).sigma=sigma then weight profile else 0 else 0)
  refine (Eq.trans ?_ third).trans ?_
  · apply congrArg List.sum
    apply List.map_congr_left
    intro profile _
    exact ite_cond_congr rfl
  · apply congrArg List.sum
    apply List.map_congr_left
    intro sing _
    have guards :
        (profiles.map (fun profile => if (Classical.choose profile.property).sing=sing then
          if (Classical.choose profile.property).children.length=j then
            if (Classical.choose profile.property).sigma=sigma then weight profile else 0 else 0 else 0)).sum=
        markedTowerRootArithmeticDimensionGraphCensus vertices header marks sigma j sing := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro profile _
      by_cases hs : (Classical.choose profile.property).sing=sing <;>
        by_cases hj : (Classical.choose profile.property).children.length=j <;>
        by_cases hσ : (Classical.choose profile.property).sigma=sigma <;>
        simp only [MarkedTowerReturnedNumericDimensionSelect,hs,hj,hσ,ite_true,ite_false,and_true,and_false,weight]
    exact guards.trans (marked_tower_original_root_ENTIRE_dimension_R_group_divmod vertices header marks sigma j sing).2.symm

noncomputable def markedTowerRootArithmeticOrderedRowNumerator (sigma j sing : Nat) : Nat :=
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain proper) j).map (fun rows =>
    if valid : MarkedTowerRootArithmeticLoopCandidateValid plain proper (sing,sigma,rows) then
      markedTowerRootArithmeticFixedIndexRTerm vertices header marks
        (markedTowerRootArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩) else 0)).sum

theorem marked_tower_original_root_ENTIRE_dimension_R_literal_ordered_rows (sigma j sing : Nat)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length+1) :
    markedTowerRootArithmeticDimensionNumerator vertices header marks sigma j sing=
      markedTowerRootArithmeticOrderedRowNumerator vertices header marks sigma j sing :=
  fr503_root_dimension_literal_rows _ _ sigma j sing
    (markedTowerRootArithmeticFixedIndexRTerm vertices header marks) sigmaBound arityBound singBound

theorem marked_tower_original_root_ENTIRE_dimension_R_large_marked_arity_zero (sigma j sing : Nat)
    (large : (markedTowerNumericProperColorPool vertices header marks true).elements.length<sigma+j) :
    markedTowerRootArithmeticDimensionNumerator vertices header marks sigma j sing=0 := by
  unfold markedTowerRootArithmeticDimensionNumerator
  have weights : ∀ loop : MarkedTowerNumericRootProfileLoop
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length,
      (if MarkedTowerReturnedNumericDimensionSelect sigma j sing loop then
        markedTowerRootArithmeticFixedIndexRTerm vertices header marks loop else 0)=0 := by
    intro loop
    by_cases selected : MarkedTowerReturnedNumericDimensionSelect sigma j sing loop
    · rw [ite_eq_left selected]
      have absent : ∃ row ∈ loop.children,row.2.1=0 := by
        apply Classical.byContradiction
        intro noZero
        have positive : ∀ row ∈ loop.children,0<row.2.1 := by
          intro row member
          have nonzero : row.2.1≠0 := fun zero => noZero ⟨row,member,zero⟩
          omega
        have length := fr489_positive_marks_length loop.children positive
        have total := loop.markTotal
        have sigmaEq := selected.1
        have arityEq := selected.2.1
        omega
      exact marked_tower_original_root_ENTIRE_zero_mark_fat_child_ordered_R_term vertices header marks loop absent
    · rw [ite_eq_right selected]
  exact (congrArg List.sum (List.map_congr_left (fun loop _ => weights loop))).trans (sum_map_zero_weights _)

/-- The full literal ordered-row accumulator has zero remainder and the exact
    original graph census after J!, without any termwise division. -/
theorem marked_tower_original_root_ENTIRE_literal_row_R_group_divmod (sigma j sing : Nat)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length+1) :
    let acc := markedTowerRootArithmeticOrderedRowNumerator vertices header marks sigma j sing
    acc % Factorial j=0 ∧ acc / Factorial j=
      markedTowerRootArithmeticDimensionGraphCensus vertices header marks sigma j sing := by
  rw [←marked_tower_original_root_ENTIRE_dimension_R_literal_ordered_rows vertices header marks sigma j sing
    sigmaBound arityBound singBound]
  exact marked_tower_original_root_ENTIRE_dimension_R_group_divmod vertices header marks sigma j sing

/-- Literal root row words use the actual mark budget for J. Zero-mark fat
    rows are rejected by the physical child stock, before the group division. -/
noncomputable def markedTowerRootArithmeticMarkedJGroupedPhysicalRCensus : Nat :=
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (proper+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        markedTowerRootArithmeticOrderedRowNumerator vertices header marks sigma j sing / Factorial j)).sum)).sum)).sum

/-- ENTIRE original root graphs with the literal ordered child-row loop and
    sigma/J/sing bounds, including zero-mark rejection and exact final J!. -/
theorem marked_tower_original_root_ENTIRE_marked_J_literal_row_R_census :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      markedTowerRootArithmeticMarkedJGroupedPhysicalRCensus vertices header marks := by
  rw [marked_tower_original_root_ENTIRE_ALL_sigma_J_sing_physical_R_census]
  unfold markedTowerRootArithmeticGroupedPhysicalRCensus markedTowerRootArithmeticMarkedJGroupedPhysicalRCensus
  dsimp only
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  have trimmed := fr489_range_sum_zero_tail
    ((markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    ((markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1) (by omega)
    (fun j => ((List.range ((markedTowerNumericProperColorPool vertices header marks false).elements.length+1)).map
      (fun sing => markedTowerRootArithmeticDimensionNumerator vertices header marks sigma j sing / Factorial j)).sum)
    (by
      intro j large
      have zeros : ∀ sing,markedTowerRootArithmeticDimensionNumerator vertices header marks sigma j sing / Factorial j=0 := by
        intro sing
        rw [marked_tower_original_root_ENTIRE_dimension_R_large_marked_arity_zero
          vertices header marks sigma j sing (by omega),Nat.zero_div]
      exact (congrArg List.sum (List.map_congr_left (fun sing _ => zeros sing))).trans (sum_map_zero_weights _))
  refine trimmed.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro j jMember
  apply congrArg List.sum
  apply List.map_congr_left
  intro sing singMember
  exact congrArg (fun n => n / Factorial j)
    (marked_tower_original_root_ENTIRE_dimension_R_literal_ordered_rows vertices header marks sigma j sing
      (List.mem_range.mp sigmaMember) (by have bounded := List.mem_range.mp jMember; omega)
      (List.mem_range.mp singMember))

end WholeRootDimensionGroups
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def markedTowerFiniteRootChildrenSingleTagLabels
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
    (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :
    LabelIso {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children}
      (MarkedTowerFiniteCompatibleALLChildNativeFullTags fuel vertices frame marks 0) := by
  let tags : LabelIso
      {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children}
      (Sigma (fun children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
          MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children} =>
        MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children.val 0)) := {
    forward := fun children => ⟨children,fun _ _ => 0⟩
    backward := fun data => data.fst
    left_inverse := fun _ => rfl
    right_inverse := by
      rintro ⟨children,tag⟩
      refine Sigma.ext rfl ?_
      apply heq_of_eq
      funext q a
      exact Fin.ext (by have bounded := (tag q a).isLt; omega) }
  exact tags.trans (markedTowerFiniteCompatibleALLChildNativeFullTagLabels fuel vertices frame marks 0)

public theorem fr504_single_color_population {A : Type u} (pool : FiniteListing A)
    (tag : A → Fin 1) :
    (colorPopulationVector pool tag (Fin.last 0)).val=pool.elements.length := by
  have total := color_population_vector_total pool (finListing 1) tag
  change ((List.finRange (0+1)).map (fun i => (colorPopulationVector pool tag i).val)).sum=_ at total
  rw [List.finRange_succ_last] at total
  simpa using total

section RootSingleTag
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame)
variable (key : MarkedTowerFiniteNativeFullKey frame) (supported : MarkedTowerRootFULLKeySupport key)

include supported in
theorem marked_tower_finite_root_ENTIRE_single_tag_weight
    (children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
      MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children}) :
    markedTowerFiniteNativeFULLKeyChildFullTagWeight fuel vertices frame marks indexing key 0
      (fun i => Fin.elim0 i)
      ((markedTowerFiniteRootChildrenSingleTagLabels fuel vertices frame marks).forward children)=
      (frame.vertices.elements.map
        (markedTowerFiniteRootFULLKeyCellScalarLift fuel vertices frame marks indexing key children.val)).prod := by
  have tags :
      (markedTowerFiniteALLChildNativeFullTagLabels fuel vertices frame marks children.val 0).backward
        ((markedTowerFiniteRootChildrenSingleTagLabels fuel vertices frame marks).forward children).snd=
      fun _ _ => 0 := by
    funext q a
    apply Fin.ext
    have bounded := ((markedTowerFiniteALLChildNativeFullTagLabels fuel vertices frame marks children.val 0).backward
      ((markedTowerFiniteRootChildrenSingleTagLabels fuel vertices frame marks).forward children).snd q a).isLt
    omega
  unfold markedTowerFiniteNativeFULLKeyChildFullTagWeight
  let t := (markedTowerFiniteALLChildNativeFullTagLabels fuel vertices frame marks children.val 0).backward
    ((markedTowerFiniteRootChildrenSingleTagLabels fuel vertices frame marks).forward children).snd
  change (markedTowerFiniteNativeFULLKeyChildTagResidual fuel vertices frame marks key 0
    (fun i => Fin.elim0 i) children.val t : Int)*
    markedTowerFiniteNativeFULLKeyFixedChildTagLiftProduct fuel vertices frame marks indexing key 0 children.val t=_
  change t=(fun _ _ => 0) at tags
  rw [tags]
  have residual : markedTowerFiniteNativeFULLKeyChildTagResidual fuel vertices frame marks key 0
      (fun i => Fin.elim0 i) children.val (fun _ _ => 0)=1 := by
    simp [markedTowerFiniteNativeFULLKeyChildTagResidual,supported.2,numericColorPopulationCoefficient,finListing,Factorial]
  rw [residual,Int.natCast_one,Int.one_mul]
  unfold markedTowerFiniteNativeFULLKeyFixedChildTagLiftProduct
  have fatProduct := weighted_subtype_product_integer frame.vertices (MarkedTowerPhysicalCellFat frame)
    (markedTowerFiniteRootFULLKeyCellScalarLift fuel vertices frame marks indexing key children.val)
  have allProduct :
      (frame.vertices.elements.map (fun q => if MarkedTowerPhysicalCellFat frame q then
        markedTowerFiniteRootFULLKeyCellScalarLift fuel vertices frame marks indexing key children.val q else 1)).prod=
      (frame.vertices.elements.map
        (markedTowerFiniteRootFULLKeyCellScalarLift fuel vertices frame marks indexing key children.val)).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro q _
    by_cases fat : MarkedTowerPhysicalCellFat frame q
    · rw [ite_eq_left fat]
    · rw [ite_eq_right fat,markedTowerFiniteRootFULLKeyCellScalarLift,dite_eq_right fat]
  refine Eq.trans ?_ (fatProduct.trans allProduct)
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  have shot := supported.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward q)
  have population := fr504_single_color_population
    (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children.val q.val q.property)
    (fun _ => (0 : Fin 1))
  have absent : ¬∃ a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children.val q.val q.property,
      (0 : Fin 1)≠Fin.last 0 := by simp
  simp only [shot,Bool.false_eq_true,absent,ite_true,bitValue,Nat.sub_zero]
  rw [population]
  simp only [markedTowerFullExitSignaturePrefix,finListing,List.finRange_zero,List.map_nil,List.sum_nil,
    markedTowerFiniteRootFULLKeyCellScalarLift,dite_eq_left q.property]

include supported in
theorem marked_tower_finite_root_ENTIRE_scalar_sum_single_tag_census :
    markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing key=
      markedTowerFiniteNativeFULLKeyChildFullTagHistogramCensus fuel vertices frame marks indexing key 0
        (fun i => Fin.elim0 i) := by
  unfold markedTowerFiniteRootFULLKeyChildScalarSum markedTowerFiniteNativeFULLKeyChildFullTagHistogramCensus
  exact weighted_sum_relabel_integer
    (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks)
    (markedTowerFiniteCompatibleALLChildNativeFullTagsListing fuel vertices frame marks 0)
    (markedTowerFiniteRootChildrenSingleTagLabels fuel vertices frame marks) _ _
    (fun children => (marked_tower_finite_root_ENTIRE_single_tag_weight fuel vertices frame marks indexing key supported children).symm)

include supported in
theorem marked_tower_finite_root_ENTIRE_scalar_sum_depth_one_signatures :
    markedTowerFiniteRootFULLKeyChildScalarSum fuel vertices frame marks indexing key=
      if (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) then
        markedTowerFiniteIndependentChildSignatureHistogramConvolution fuel vertices frame marks indexing key 0
          (fun i => Fin.elim0 i) else 0 := by
  rw [marked_tower_finite_root_ENTIRE_scalar_sum_single_tag_census fuel vertices frame marks indexing key supported,
    marked_tower_finite_ENTIRE_child_signature_census_with_exact_mark_guard]

end RootSingleTag

/-- The actual root entry supplies the missing physical label for every child's
    fresh return; no grammar or native outer graph is assumed. -/
theorem marked_tower_physical_root_ENTIRE_ALL_child_original_fuel_bound
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) :
    ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤2*vertices.elements.length := by
  intro q
  have different := marked_tower_physical_ENTIRE_fat_cell_nonroot frame q.val q.property
  let cells := subtypeListing vertices (fun a => frame.owner a=q.val)
  let inject : Option {a : C // frame.owner a=q.val} → C := fun a => a.elim (frame.entry frame.root) Subtype.val
  have outside (a : {a : C // frame.owner a=q.val}) : a.val≠frame.entry frame.root := by
    intro same
    exact different (a.property.symm.trans ((congrArg frame.owner same).trans (frame.entryIn frame.root)))
  have one := cardinality_injection ⟨optionListing cells⟩ ⟨vertices⟩ inject (by
    intro a b same
    cases a with
    | none => cases b with
      | none => rfl
      | some b => exact False.elim (outside b same.symm)
    | some a => cases b with
      | none => exact False.elim (outside a same)
      | some b => exact congrArg some (Subtype.ext same))
  rw [cardinality_from_listing _ (optionListing cells),cardinality_from_listing _ vertices] at one
  exact Nat.mul_le_mul_left 2 one

/-- Root scalar factors use the entire original returned graph/signature stock
    at depth one, with the actual finite-code fuel discharged physically. -/
theorem marked_tower_original_root_ENTIRE_scalar_sum_original_depth_one_signatures
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (supported : MarkedTowerRootFULLKeySupport key) :
    markedTowerFiniteRootFULLKeyChildScalarSum (2*vertices.elements.length) vertices frame marks indexing key=
      if (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) then
        markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks indexing key 0
          (fun i => Fin.elim0 i) else 0 := by
  rw [marked_tower_finite_root_ENTIRE_scalar_sum_depth_one_signatures
    (2*vertices.elements.length) vertices frame marks indexing key supported,
    marked_tower_finite_ENTIRE_child_signature_convolution_original_graphs
      (2*vertices.elements.length) vertices frame marks indexing key 0 (fun i => Fin.elim0 i)
      (marked_tower_physical_root_ENTIRE_ALL_child_original_fuel_bound vertices frame)]

/-- Literal W observations over every physical child and its complete signature
    box. The table argument can be the terminating evaluator or a cached read. -/
noncomputable def markedTowerPhysicalMixedEntryWSignatureConvolution
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat)
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) : Int :=
  ((markedTowerFiniteIndependentALLChildFullSignaturesListing vertices frame depth).elements.map (fun signatures =>
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
      let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
      ((if decide (marks (frame.entry q.val)) then selectionSize cell.elements (fun a => marks a.val) else 1 : Nat) : Int)*
        table cell.elements.length (selectionSize cell.elements (fun a => marks a.val))
          (decide (marks (frame.entry q.val))) (depth+1) (fun i => (signatures q i).val))).prod *
      ((markedTowerFiniteIndependentSignatureHardResidual vertices frame key depth hist signatures : Int)*
        markedTowerFiniteIndependentSignatureLiftProduct vertices frame indexing key depth signatures))).sum

theorem marked_tower_original_ENTIRE_mixed_child_signature_convolution_W_evaluator
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerNumericMixedEntryChildSignatureHistogramConvolution vertices frame marks indexing key depth hist=
      markedTowerPhysicalMixedEntryWSignatureConvolution vertices frame marks indexing key depth hist
        (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) := by
  unfold markedTowerNumericMixedEntryChildSignatureHistogramConvolution markedTowerPhysicalMixedEntryWSignatureConvolution
  simp only [marked_tower_numeric_returned_ENTIRE_mixed_entry_physical_size_evaluator]

/-- The actual physical root's complete child population is evaluated by W at
    depth one after its true colored-entry designation factor. -/
theorem marked_tower_original_root_ENTIRE_entry_scaled_child_sum_W_evaluator
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (supported : MarkedTowerRootFULLKeySupport key) :
    (((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod : Int)*
        markedTowerFiniteRootFULLKeyChildScalarSum (2*vertices.elements.length) vertices frame marks indexing key=
      if (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) then
        markedTowerPhysicalMixedEntryWSignatureConvolution vertices frame marks indexing key 0 (fun i => Fin.elim0 i)
          (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) else 0 := by
  rw [marked_tower_original_root_ENTIRE_scalar_sum_original_depth_one_signatures vertices frame marks indexing key supported]
  by_cases populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q
  · rw [ite_eq_left populated,ite_eq_left populated,
      marked_tower_original_ENTIRE_child_signature_convolution_mixed_entry_product,
      marked_tower_original_ENTIRE_mixed_child_signature_convolution_W_evaluator]
  · rw [ite_eq_right populated,ite_eq_right populated,Int.mul_zero]

/-- Every depth-one signature query in the root convolution is an actual
    shared-cache W read, valid for all modeled cold or warm caches. -/
theorem marked_tower_original_ENTIRE_mixed_child_signature_convolution_shared_W
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat)
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    markedTowerPhysicalMixedEntryWSignatureConvolution vertices frame marks indexing key depth hist
        (fun size proper em d h => standaloneCfgDictionaryRead (markedTowerWCachedSource size proper em d cache).1 h)=
      markedTowerPhysicalMixedEntryWSignatureConvolution vertices frame marks indexing key depth hist
        (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) := by
  unfold markedTowerPhysicalMixedEntryWSignatureConvolution
  apply congrArg List.sum
  apply List.map_congr_left
  intro signatures _
  apply congrArg (fun coefficient : Int => coefficient*
    ((markedTowerFiniteIndependentSignatureHardResidual vertices frame key depth hist signatures : Int)*
      markedTowerFiniteIndependentSignatureLiftProduct vertices frame indexing key depth signatures))
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  dsimp only
  rw [marked_tower_native_ENTIRE_shared_cache_physical_size_evaluator _ _ _ (depth+1) (by omega) _ cache models]


public theorem fr504_nat_scale_toNat (n : Nat) (z : Int) : ((n : Int)*z).toNat=n*z.toNat := by
  cases z with
  | ofNat k =>
    change ((n : Int)*(k : Int)).toNat=n*k
    rw [←Int.natCast_mul,Int.toNat_natCast]
  | negSucc k =>
    change ((n : Int)*(-(k+1 : Nat) : Int)).toNat=n*0
    rw [Int.mul_neg,←Int.natCast_mul,Int.toNat_neg_natCast,Nat.mul_zero]

/-- The sparse R table applied to complete physical W signature convolutions,
    with the true fat-cell mark restriction. -/
noncomputable def markedTowerPhysicalRootWRCoefficient
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) : Nat :=
  ((levelRootNativeSparseTable frame.vertices.elements.length
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))
    (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))).map (fun entry =>
      entry.2 * (if (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) then
        markedTowerPhysicalMixedEntryWSignatureConvolution vertices frame marks indexing
          (markedTowerRootDegreeFULLKey entry.1) 0 (fun i => Fin.elim0 i) table else 0).toNat)).sum

/-- Colored-entry choices are absorbed into every actual fixed-index R
    coefficient using the entire original child graph stock, not a prefix. -/
theorem marked_tower_original_root_ENTIRE_entry_scaled_R_coefficient_W
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod *
        markedTowerFiniteRootFixedIndexRCoefficient (2*vertices.elements.length) vertices frame marks indexing=
      markedTowerPhysicalRootWRCoefficient vertices frame marks indexing
        (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) := by
  unfold markedTowerFiniteRootFixedIndexRCoefficient markedTowerPhysicalRootWRCoefficient
  rw [←sum_map_mul_left_nat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  have evaluated := marked_tower_original_root_ENTIRE_entry_scaled_child_sum_W_evaluator vertices frame marks indexing
    (markedTowerRootDegreeFULLKey entry.1) ⟨fun _ => rfl,rfl⟩
  have natural := congrArg Int.toNat evaluated
  rw [fr504_nat_scale_toNat] at natural
  rw [←natural]
  ac_rfl

theorem marked_tower_original_root_ENTIRE_R_coefficient_shared_W
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    markedTowerPhysicalRootWRCoefficient vertices frame marks indexing
        (fun size proper em d h => standaloneCfgDictionaryRead (markedTowerWCachedSource size proper em d cache).1 h)=
      markedTowerPhysicalRootWRCoefficient vertices frame marks indexing
        (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) := by
  unfold markedTowerPhysicalRootWRCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  rw [marked_tower_original_ENTIRE_mixed_child_signature_convolution_shared_W vertices frame marks indexing
    (markedTowerRootDegreeFULLKey entry.1) 0 (fun i => Fin.elim0 i) cache models]

/-- Ordered root allocations retain both physical color pools; W already
    contains the colored-entry designation choices. -/
def markedTowerNumericRootOrderedAllocationFactor {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) : Nat :=
  Binomial plain loop.sing *
    numericSequentialMultinomial (plain-loop.sing) (loop.children.map (fun row => row.1-row.2.1)) *
    (Binomial marks loop.sigma *
      numericSequentialMultinomial (marks-loop.sigma) (loop.children.map (fun row => row.2.1)))

section RootArithmeticW
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
variable (loop : MarkedTowerNumericRootProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

noncomputable def markedTowerRootArithmeticWRTerm
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) : Nat :=
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  markedTowerNumericRootOrderedAllocationFactor loop *
    markedTowerPhysicalRootWRCoefficient vertices frame marks
      (markedTowerNumericRootChildIndexing vertices header marks loop) table

/-- Every actual ordered root term is its complete W-evaluated R coefficient
    with the direct two-color binomial/multinomial allocation factor. -/
theorem marked_tower_original_root_ENTIRE_ordered_R_term_W :
    markedTowerRootArithmeticFixedIndexRTerm vertices header marks loop=
      markedTowerRootArithmeticWRTerm vertices header marks loop
        (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  have evaluated := marked_tower_original_root_ENTIRE_entry_scaled_R_coefficient_W vertices frame marks
    (markedTowerNumericRootChildIndexing vertices header marks loop)
  rw [marked_tower_numeric_root_ENTIRE_actual_fat_entry_choice_product vertices header marks loop] at evaluated
  unfold markedTowerRootArithmeticFixedIndexRTerm markedTowerRootArithmeticWRTerm
    markedTowerNumericRootOrderedLabelFactor
  change (markedTowerNumericRootOrderedAllocationFactor loop * _)*_=_
  rw [Nat.mul_assoc,evaluated]

theorem marked_tower_original_root_ENTIRE_ordered_R_term_shared_W
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    markedTowerRootArithmeticWRTerm vertices header marks loop
        (fun size proper em d h => standaloneCfgDictionaryRead (markedTowerWCachedSource size proper em d cache).1 h)=
      markedTowerRootArithmeticWRTerm vertices header marks loop
        (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) := by
  unfold markedTowerRootArithmeticWRTerm
  dsimp only
  rw [marked_tower_original_root_ENTIRE_R_coefficient_shared_W _ _ _ _ cache models]

omit loop in
noncomputable def markedTowerRootArithmeticWOrderedRowNumerator
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int)
    (sigma j sing : Nat) : Nat :=
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain proper) j).map (fun rows =>
    if valid : MarkedTowerRootArithmeticLoopCandidateValid plain proper (sing,sigma,rows) then
      markedTowerRootArithmeticWRTerm vertices header marks
        (markedTowerRootArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩) table else 0)).sum

omit loop in
theorem marked_tower_original_root_ENTIRE_literal_row_R_numerator_W (sigma j sing : Nat) :
    markedTowerRootArithmeticOrderedRowNumerator vertices header marks sigma j sing=
      markedTowerRootArithmeticWOrderedRowNumerator vertices header marks
        (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) sigma j sing := by
  unfold markedTowerRootArithmeticOrderedRowNumerator markedTowerRootArithmeticWOrderedRowNumerator
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  split
  · exact marked_tower_original_root_ENTIRE_ordered_R_term_W vertices header marks _
  · rfl

omit loop in
/-- The entire literal W accumulator has exact whole-group J! division. -/
theorem marked_tower_original_root_ENTIRE_literal_row_W_group_divmod (sigma j sing : Nat)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length+1) :
    let acc := markedTowerRootArithmeticWOrderedRowNumerator vertices header marks
      (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) sigma j sing
    acc % Factorial j=0 ∧ acc / Factorial j=
      markedTowerRootArithmeticDimensionGraphCensus vertices header marks sigma j sing := by
  rw [←marked_tower_original_root_ENTIRE_literal_row_R_numerator_W vertices header marks sigma j sing]
  exact marked_tower_original_root_ENTIRE_literal_row_R_group_divmod vertices header marks sigma j sing
    sigmaBound arityBound singBound

omit loop in
noncomputable def markedTowerRootArithmeticMarkedJGroupedWRCensus
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) : Nat :=
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (proper+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        markedTowerRootArithmeticWOrderedRowNumerator vertices header marks table sigma j sing / Factorial j)).sum)).sum)).sum

omit loop in
/-- ENTIRE original joint-core root graphs, with every actual root allocation,
    literal child row, R coefficient and depth-one W signature convolution. -/
theorem marked_tower_original_root_ENTIRE_marked_J_literal_row_W_census :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      markedTowerRootArithmeticMarkedJGroupedWRCensus vertices header marks
        (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) := by
  rw [marked_tower_original_root_ENTIRE_marked_J_literal_row_R_census]
  unfold markedTowerRootArithmeticMarkedJGroupedPhysicalRCensus markedTowerRootArithmeticMarkedJGroupedWRCensus
  dsimp only
  simp only [marked_tower_original_root_ENTIRE_literal_row_R_numerator_W]

omit loop in
theorem marked_tower_original_root_ENTIRE_literal_row_W_numerator_shared_cache
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) (sigma j sing : Nat) :
    markedTowerRootArithmeticWOrderedRowNumerator vertices header marks
        (fun size proper em d h => standaloneCfgDictionaryRead (markedTowerWCachedSource size proper em d cache).1 h) sigma j sing=
      markedTowerRootArithmeticWOrderedRowNumerator vertices header marks
        (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) sigma j sing := by
  unfold markedTowerRootArithmeticWOrderedRowNumerator
  dsimp only
  simp only [marked_tower_original_root_ENTIRE_ordered_R_term_shared_W vertices header marks _ cache models]

omit loop in
/-- Cold and modeled warm W reads evaluate the same complete original-root
    census. This is query correctness, separate from parent cache threading. -/
theorem marked_tower_original_root_ENTIRE_marked_J_literal_row_shared_W_census
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      markedTowerRootArithmeticMarkedJGroupedWRCensus vertices header marks
        (fun size proper em d h => standaloneCfgDictionaryRead (markedTowerWCachedSource size proper em d cache).1 h) := by
  rw [marked_tower_original_root_ENTIRE_marked_J_literal_row_W_census]
  unfold markedTowerRootArithmeticMarkedJGroupedWRCensus
  dsimp only
  simp only [marked_tower_original_root_ENTIRE_literal_row_W_numerator_shared_cache vertices header marks cache models]

end RootArithmeticW
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- Ordered W observations over every independently bounded child signature. -/
noncomputable def markedTowerOrderedNumericWSignatureConvolution {plain proper : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain proper) (depth : Nat) (hist : Fin depth → Nat)
    (hard : Nat) (inputs : Fin loop.children.length → Nat×Bool)
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) : Int :=
  ((markedTowerOrderedNumericChildFullSignaturesListing loop depth).elements.map (fun signatures =>
    ((finListing loop.children.length).elements.map (fun i =>
      let row := markedTowerNumericReturnedProfileRow loop i
      ((if row.2.2 then row.2.1 else 1 : Nat) : Int)*
        table row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val))).prod *
    ((markedTowerOrderedNumericSignatureHardResidual loop depth hist hard signatures : Int)*
      markedTowerOrderedNumericSignatureLiftProduct loop depth inputs signatures))).sum

section RootOrderedSignatures
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
variable (loop : MarkedTowerNumericRootProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

noncomputable def markedTowerNumericRootFatChildLabels :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    LabelIso (Fin loop.children.length) {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  let slots := markedTowerNumericRootChildSlotLabels vertices header marks loop
  exact {
    forward := fun i => ⟨(slots.forward i).val,(slots.forward i).property.2⟩
    backward := fun q => slots.backward ⟨q.val,
      marked_tower_physical_ENTIRE_fat_cell_nonroot frame q.val q.property,q.property⟩
    left_inverse := slots.left_inverse
    right_inverse := fun q => Subtype.ext (congrArg
      (fun r : {q : frame.quotient // markedTowerPhysicalChildSlots frame q} => r.val) (slots.right_inverse _)) }

theorem marked_tower_numeric_root_ENTIRE_fat_child_row_coordinates
    (i : Fin loop.children.length) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    let q := (markedTowerNumericRootFatChildLabels vertices header marks loop).forward i
    let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
    (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q.val)))=
      markedTowerNumericReturnedProfileRow loop i :=
  marked_tower_numeric_root_ENTIRE_entry_shape_child_row_coordinates vertices header marks loop i

public theorem fr505_option_length {A : Type} (vertices : FiniteListing A) :
    (optionListing vertices).elements.length=vertices.elements.length+1 := by
  change (uniqueList (none::vertices.elements.map some)).length=_
  have nodup : (none::vertices.elements.map some).Nodup :=
    List.nodup_cons.mpr ⟨by simp,nodup_map_on vertices.nodup (fun _ _ _ _ same => Option.some.inj same)⟩
  rw [uniqueList_eq_of_nodup nodup,List.length_cons,List.length_map]

theorem marked_tower_numeric_root_ENTIRE_child_signature_bound
    (i : Fin loop.children.length) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    let q := (markedTowerNumericRootFatChildLabels vertices header marks loop).forward i
    (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length+1=
      (markedTowerNumericReturnedProfileRow loop i).1+2 := by
  dsimp only
  rw [fr505_option_length]
  have size := congrArg (fun row : MarkedTowerNumericChildRow => row.1)
    (marked_tower_numeric_root_ENTIRE_fat_child_row_coordinates vertices header marks loop i)
  dsimp only at size
  rw [size]

noncomputable def markedTowerNumericRootOrderedFullSignatureLabels (depth : Nat) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    LabelIso (MarkedTowerFiniteIndependentALLChildFullSignatures vertices frame depth)
      (MarkedTowerOrderedNumericChildFullSignatures loop depth) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  let slots := markedTowerNumericRootFatChildLabels vertices header marks loop
  exact (dependentPiReindexLabels slots
    (fun q => MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q)).trans
    (dependentPiFiberwiseLabels
      (fun i => MarkedTowerFiniteIndependentChildFullSignature vertices frame depth (slots.forward i))
      (fun i => Fin (depth+1) → Fin ((markedTowerNumericReturnedProfileRow loop i).1+2))
      (fun i => dependentPiFiberwiseLabels _ _ (fun _ => finLabelIso
        (marked_tower_numeric_root_ENTIRE_child_signature_bound vertices header marks loop i))))

theorem marked_tower_numeric_root_ENTIRE_ordered_signature_forward_coordinates
    (depth : Nat)
    (signatures : MarkedTowerFiniteIndependentALLChildFullSignatures vertices
      (markedTowerFiniteEntryShapeFrame vertices
        (markedTowerNumericRootEntryShape vertices header marks loop)) depth)
    (i : Fin loop.children.length) (j : Fin (depth+1)) :
    ((markedTowerNumericRootOrderedFullSignatureLabels vertices header marks loop depth).forward signatures i j).val=
      (signatures ((markedTowerNumericRootFatChildLabels vertices header marks loop).forward i) j).val := rfl

noncomputable def markedTowerNumericRootOrderedSourceInputs :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    MarkedTowerFiniteNativeFullKey frame → Fin loop.children.length → Nat×Bool :=
  fun key i =>
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    let q := (markedTowerNumericRootFatChildLabels vertices header marks loop).forward i
    let index := (markedTowerPhysicalNativeFatChildIndexLabels frame
      (markedTowerNumericRootChildIndexing vertices header marks loop)).backward q
    ((key.1 index).1.val-bitValue (key.1 index).2,(key.1 index).2)

theorem marked_tower_numeric_root_ENTIRE_ordered_signature_hard_residual
    (depth : Nat) (hist : Fin depth → Nat)
    (key : MarkedTowerFiniteNativeFullKey (markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)))
    (signatures : MarkedTowerFiniteIndependentALLChildFullSignatures vertices
      (markedTowerFiniteEntryShapeFrame vertices
        (markedTowerNumericRootEntryShape vertices header marks loop)) depth) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    markedTowerFiniteIndependentSignatureHardResidual vertices frame key depth hist signatures=
      markedTowerOrderedNumericSignatureHardResidual loop depth hist (key.2.val-levelChildDegreeWordShots key.1)
        ((markedTowerNumericRootOrderedFullSignatureLabels vertices header marks loop depth).forward signatures) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  let slots := markedTowerNumericRootFatChildLabels vertices header marks loop
  let labels := markedTowerNumericRootOrderedFullSignatureLabels vertices header marks loop depth
  have sums : (fun j : Fin depth => ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
      (fun q => (signatures q j.castSucc).val)).sum)=
      (fun j : Fin depth => ((finListing loop.children.length).elements.map
        (fun i => (labels.forward signatures i j.castSucc).val)).sum) := by
    funext j
    exact (weighted_sum_relabel (finListing loop.children.length)
      (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) slots
      (fun i => (labels.forward signatures i j.castSucc).val) (fun q => (signatures q j.castSucc).val)
      (fun _ => rfl)).symm
  unfold markedTowerFiniteIndependentSignatureHardResidual markedTowerOrderedNumericSignatureHardResidual
  dsimp only
  have guards := congrArg (fun f : Fin depth → Nat => ∀ j,f j≤hist j) sums
  by_cases populated : ∀ j : Fin depth,
      ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
        (fun q => (signatures q j.castSucc).val)).sum≤hist j
  · rw [ite_eq_left populated,ite_eq_left (Eq.mp guards populated)]
    exact congrArg (fun f : Fin depth → Nat =>
      numericColorPopulationCoefficient (key.2.val-levelChildDegreeWordShots key.1)
        (finListing depth).elements (fun j => hist j-f j)) sums
  · rw [ite_eq_right populated,ite_eq_right (fun hit => populated (Eq.mpr guards hit))]

theorem marked_tower_numeric_root_ENTIRE_ordered_signature_lift_product
    (depth : Nat)
    (key : MarkedTowerFiniteNativeFullKey (markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)))
    (signatures : MarkedTowerFiniteIndependentALLChildFullSignatures vertices
      (markedTowerFiniteEntryShapeFrame vertices
        (markedTowerNumericRootEntryShape vertices header marks loop)) depth) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    markedTowerFiniteIndependentSignatureLiftProduct vertices frame
      (markedTowerNumericRootChildIndexing vertices header marks loop) key depth signatures=
      markedTowerOrderedNumericSignatureLiftProduct loop depth
        (markedTowerNumericRootOrderedSourceInputs vertices header marks loop key)
        ((markedTowerNumericRootOrderedFullSignatureLabels vertices header marks loop depth).forward signatures) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  let slots := markedTowerNumericRootFatChildLabels vertices header marks loop
  unfold markedTowerFiniteIndependentSignatureLiftProduct markedTowerOrderedNumericSignatureLiftProduct
  exact (weighted_product_relabel_integer (finListing loop.children.length)
    (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) slots _ _ (fun _ => rfl)).symm

end RootOrderedSignatures
end ReducibleFlow.Formal
