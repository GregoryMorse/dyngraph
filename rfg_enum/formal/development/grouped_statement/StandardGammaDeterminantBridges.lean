module
public import StandardGammaDeterminantModels
public import GammaDeterminantCaller

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
open scoped BigOperators

def gammaPermutationLabels {V : Type} (permutation : Equiv.Perm V) : LabelIso V V :=
  ⟨permutation,permutation.symm,permutation.symm_apply_apply,permutation.apply_symm_apply⟩

theorem gamma_permutation_labels_swap {V : Type} (permutation : Equiv.Perm V) (a b : V) :
    gammaPermutationLabels (permutation*Equiv.swap a b)=
      (swapLabelIso a b).trans (gammaPermutationLabels permutation) := by
  apply label_iso_ext
  intro x
  change permutation (Equiv.swap a b x)=permutation (swapLabels a b x)
  apply congrArg permutation
  by_cases first : x=a <;> by_cases second : x=b <;>
    simp [Equiv.swap_apply_def,swapLabels,first,second,eq_comm]

/-- Both signs equal one at the identity and change sign under every
right transposition. This proves equality on every finite permutation. -/
theorem gamma_native_sign_standard {V : Type} [Fintype V]
    (vertices : FiniteListing V) (permutation : Equiv.Perm V) :
    electionT2DeterminantSign vertices (gammaPermutationLabels permutation)=
      ((Equiv.Perm.sign permutation : Intˣ) : Int) := by
  refine Equiv.Perm.swap_induction_on' permutation ?_ ?_
  · have same : gammaPermutationLabels (1 : Equiv.Perm V)=LabelIso.identity V := by
      apply label_iso_ext
      intro x
      rfl
    rw [same,election_t2_determinant_ENTIRE_identity_permutation_sign_ONE,Equiv.Perm.sign_one]
    rfl
  · intro prior a b different ih
    rw [gamma_permutation_labels_swap,
      election_t2_determinant_ENTIRE_original_two_rows_swap_reverses_STANDARD_permutation_sign vertices _ a b different,
      ih,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap different]
    simp

/-- Standard determinant and the native full Leibniz sum agree for EVERY
integer matrix and every complete vertex listing, not just Gamma minors. -/
theorem standard_gamma_determinant_eq {V : Type} [Finite V]
    (vertices : FiniteListing V) (matrix : V → V → Int) :
    standardGammaDeterminant matrix=gammaDeterminant vertices matrix := by
  letI : Fintype V := Fintype.ofFinite V
  letI := gamma_label_iso_finite V
  letI : Fintype (LabelIso V V) := Fintype.ofFinite _
  let labels : Equiv.Perm V ≃ LabelIso V V := {
    toFun := gammaPermutationLabels
    invFun := fun p => ⟨p.forward,p.backward,p.left_inverse,p.right_inverse⟩
    left_inv := fun _ => Equiv.ext (fun _ => rfl)
    right_inv := fun _ => by apply label_iso_ext; intro x; rfl }
  unfold standardGammaDeterminant
  rw [←Matrix.det_transpose matrix,Matrix.det_apply']
  unfold gammaDeterminant populationSum populationProduct
  apply Fintype.sum_equiv labels
  intro permutation
  change (((Equiv.Perm.sign permutation : Intˣ) : Int) *
      ∏ row, matrix row (permutation row))=
    electionT2DeterminantSign vertices (gammaPermutationLabels permutation) *
      ∏ row, matrix row (permutation row)
  rw [gamma_native_sign_standard]

end ReducibleFlow.Statement
