module
public import NumericCycleSelectionVectors
public import WeightedRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def boundedDigitVectors : (width : Nat) → (bounds : Nat → Nat) →
    List (∀ index : Fin width, Fin (bounds index.val + 1))
  | 0, _ => [fun index => Fin.elim0 index]
  | width + 1, bounds =>
    (List.finRange (bounds 0 + 1)).flatMap (fun first =>
      (boundedDigitVectors width (fun index => bounds (index + 1))).map
        (fun rest => Fin.cases (motive := fun index : Fin (width + 1) => Fin (bounds index.val + 1)) first rest))

theorem bounded_digit_vectors_complete (width : Nat) (bounds : Nat → Nat)
    (vector : ∀ index : Fin width, Fin (bounds index.val + 1)) :
    vector ∈ boundedDigitVectors width bounds := by
  induction width generalizing bounds with
  | zero =>
    change vector ∈ [fun index => Fin.elim0 index]
    exact List.mem_singleton.mpr (funext (fun index => Fin.elim0 index))
  | succ width ih =>
    change vector ∈ (List.finRange (bounds 0 + 1)).flatMap (fun first =>
      (boundedDigitVectors width (fun index => bounds (index + 1))).map
        (fun rest => Fin.cases (motive := fun index : Fin (width + 1) => Fin (bounds index.val + 1)) first rest))
    apply List.mem_flatMap.mpr
    refine ⟨vector 0, List.mem_finRange _, ?_⟩
    apply List.mem_map.mpr
    refine ⟨fun index => vector index.succ, ih _ _, ?_⟩
    funext index
    exact Fin.cases rfl (fun _ => rfl) index

theorem bounded_digit_vectors_nodup (width : Nat) (bounds : Nat → Nat) :
    (boundedDigitVectors width bounds).Nodup := by
  induction width generalizing bounds with
  | zero => simp [boundedDigitVectors]
  | succ width ih =>
    simp only [boundedDigitVectors]
    apply flatMap_nodup_on (List.nodup_finRange _)
    · intro first
      apply List.pairwise_map.mpr
      exact (ih (fun index => bounds (index + 1))).imp (by
        intro left right different same
        apply different
        funext index
        have leftAt : Fin.cases (motive := fun index : Fin (width + 1) => Fin (bounds index.val + 1))
            first left index.succ = left index := Fin.cases_succ index
        have rightAt : Fin.cases (motive := fun index : Fin (width + 1) => Fin (bounds index.val + 1))
            first right index.succ = right index := Fin.cases_succ index
        exact leftAt.symm.trans ((congrFun same index.succ).trans rightAt))
    · intro first _ second _ different left leftMember right rightMember same
      obtain ⟨leftRest, _, leftSame⟩ := List.mem_map.mp leftMember
      obtain ⟨rightRest, _, rightSame⟩ := List.mem_map.mp rightMember
      have equal := leftSame.trans (same.trans rightSame.symm)
      apply different
      have firstAt : Fin.cases (motive := fun index : Fin (width + 1) => Fin (bounds index.val + 1))
          first leftRest 0 = first := Fin.cases_zero
      have secondAt : Fin.cases (motive := fun index : Fin (width + 1) => Fin (bounds index.val + 1))
          second rightRest 0 = second := Fin.cases_zero
      exact firstAt.symm.trans ((congrFun equal 0).trans secondAt)

def boundedDigitVectorListing (width : Nat) (bounds : Nat → Nat) :
    FiniteListing (∀ index : Fin width, Fin (bounds index.val + 1)) where
  elements := boundedDigitVectors width bounds
  nodup := bounded_digit_vectors_nodup width bounds
  complete := bounded_digit_vectors_complete width bounds

def numericCycleVectorArithmeticListing (profile : NumericCycleProfile) :
    FiniteListing (NumericCycleSelectionVector profile) :=
  boundedDigitVectorListing (profile.bound + 1) profile.multiplicity

theorem numeric_cycle_vector_arithmetic_integer_sum (profile : NumericCycleProfile)
    (value : NumericCycleSelectionVector profile → Int) :
    ((numericCycleSelectionVectorListing profile).elements.map value).sum =
      ((numericCycleVectorArithmeticListing profile).elements.map value).sum :=
  weighted_sum_relabel_integer (numericCycleSelectionVectorListing profile)
    (numericCycleVectorArithmeticListing profile) (LabelIso.identity _) value value (fun _ => rfl)

theorem numeric_cycle_vector_arithmetic_sum (profile : NumericCycleProfile)
    (value : NumericCycleSelectionVector profile → Nat) :
    ((numericCycleSelectionVectorListing profile).elements.map value).sum =
      ((numericCycleVectorArithmeticListing profile).elements.map value).sum :=
  weighted_sum_relabel (numericCycleSelectionVectorListing profile)
    (numericCycleVectorArithmeticListing profile) (LabelIso.identity _) value value (fun _ => rfl)

end ReducibleFlow.Formal

