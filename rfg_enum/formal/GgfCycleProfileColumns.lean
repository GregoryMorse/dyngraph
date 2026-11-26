module
public import GgfUnrestrictedProfileProduct
public import ExpandedMassHistograms

@[expose] public section

/-! Literal sorted tuple columns in the GGF source product. Profile
bounds introduce no extra keys, and every merge retains full multiplicity. -/
namespace ReducibleFlow.Formal

theorem ggf_profile_word_histogram (profile : NumericCycleProfile) :
    unrestrictedCycleProfileWord profile =
      expandMassHistogram (List.finRange (profile.bound + 1)) Fin.val
        (fun length => profile.multiplicity length.val) := by
  unfold unrestrictedCycleProfileWord sigmaListing listSigma expandMassHistogram
  rw [List.map_flatMap]
  apply congrArg (fun rows => List.flatMap rows (List.finRange (profile.bound + 1)))
  funext length
  rw [List.map_map]
  change ((finListing (profile.multiplicity length.val)).elements.map (fun _ => length.val)) = _
  rw [List.map_const', fin_listing_length]

theorem ggf_profile_word_ordered (profile : NumericCycleProfile) :
    (unrestrictedCycleProfileWord profile).Pairwise (· ≤ ·) := by
  have indices : ∀ n, (List.finRange n).Pairwise (fun a b => a.val ≤ b.val) := by
    intro n
    induction n with
    | zero => exact List.Pairwise.nil
    | succ n ih =>
      rw [List.finRange_succ]
      apply List.pairwise_cons.mpr
      refine ⟨fun _ _ => Nat.zero_le _, ?_⟩
      exact ih.map Fin.succ (fun _ _ same => Nat.succ_le_succ same)
  rw [ggf_profile_word_histogram]
  unfold expandMassHistogram
  apply List.pairwise_flatMap.mpr
  refine ⟨fun length _ => List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _)), ?_⟩
  apply (indices (profile.bound + 1)).imp
  intro first second order a memberA b memberB
  have equalA := List.mem_replicate.mp memberA
  have equalB := List.mem_replicate.mp memberB
  exact equalA.2 ▸ (equalB.2 ▸ order)

theorem ggf_profile_word_inventory_equal (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    unrestrictedCycleProfileWord first = unrestrictedCycleProfileWord second := by
  have permutation : (unrestrictedCycleProfileWord first).Perm (unrestrictedCycleProfileWord second) := by
    apply List.perm_iff_count.mpr
    intro length
    rw [unrestricted_profile_word_multiplicity, unrestricted_profile_word_multiplicity, same]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ forward backward => Nat.le_antisymm forward backward)
    (ggf_profile_word_ordered first) (ggf_profile_word_ordered second) permutation

theorem ggf_source_sorted_profile_column (left right : NumericCycleProfile) :
    sortedMassList (unrestrictedCycleProfileWord left ++ unrestrictedCycleProfileWord right) =
      unrestrictedCycleProfileWord (numericCycleProfileSum left right) := by
  have permutation : (unrestrictedCycleProfileWord left ++ unrestrictedCycleProfileWord right).Perm
      (unrestrictedCycleProfileWord (numericCycleProfileSum left right)) := by
    apply List.perm_iff_count.mpr
    intro length
    rw [List.count_append, unrestricted_profile_word_multiplicity, unrestricted_profile_word_multiplicity,
      unrestricted_profile_word_multiplicity]
    rfl
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ forward backward => Nat.le_antisymm forward backward)
    (sorted_mass_list_ordered _) (ggf_profile_word_ordered _)
    ((sorted_mass_list_permutation _).trans permutation)

theorem ggf_source_profile_column_iff (left right output : NumericCycleProfile) :
    sortedMassList (unrestrictedCycleProfileWord left ++ unrestrictedCycleProfileWord right) =
      unrestrictedCycleProfileWord output ↔
        (numericCycleProfileSum left right).multiplicity = output.multiplicity := by
  rw [ggf_source_sorted_profile_column]
  constructor
  · intro same
    funext length
    exact (unrestricted_profile_word_multiplicity _ length).symm.trans
      ((congrArg (fun word => word.count length) same).trans (unrestricted_profile_word_multiplicity _ length))
  · exact ggf_profile_word_inventory_equal _ _

end ReducibleFlow.Formal

