module
/- Finite weighted kernels commute before any marginalization. -/
public import PopulationKernelPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open Classical
universe u v

theorem population_sum_swap {A : Type u} {B : Type v} [Finite A] [Finite B]
    (weight : A → B → Int) :
    populationSum (fun a => populationSum (weight a))=
      populationSum (fun b => populationSum (fun a => weight a b)) := by
  unfold populationSum
  exact Finset.sum_comm

/-- Pull out a scalar without discarding any joint row information. -/
theorem population_kernel_scale {I : Type u} [Finite I] total (weight : I → Nat)
    (factor : Int) (observe : (I → Nat) → Int) :
    populationKernel total weight (fun row => factor*observe row)=
      factor*populationKernel total weight observe := by
  unfold populationKernel
  rw [←population_sum_scale]
  apply congrArg populationSum
  funext row
  exact mul_left_comm _ _ _

/-- Fubini for two independent populations, with an arbitrary joint
integer observation of their complete rows. No positivity is assumed. -/
theorem population_kernel_swap {I : Type u} {J : Type v} [Finite I] [Finite J]
    firstTotal secondTotal (firstWeight : I → Nat) (secondWeight : J → Nat)
    (observe : (I → Nat) → (J → Nat) → Int) :
    populationKernel firstTotal firstWeight (fun first =>
      populationKernel secondTotal secondWeight (observe first))=
    populationKernel secondTotal secondWeight (fun second =>
      populationKernel firstTotal firstWeight (fun first => observe first second)) := by
  unfold populationKernel
  simp_rw [←population_sum_scale]
  rw [population_sum_swap]
  apply congrArg populationSum
  funext second
  apply congrArg populationSum
  funext first
  exact mul_left_comm _ _ _

/-- A zero-size source class has exactly one empty assignment and unit
weight, even when its cell alphabet is empty. Thus zero bins may be
inserted or removed without changing any continuation. -/
theorem population_kernel_zero {I : Type u} [Finite I]
    (weight : I → Nat) (observe : (I → Nat) → Int) :
    populationKernel 0 weight observe=observe (fun _ => 0) := by
  simp [populationKernel,populationMultinomial,populationSum,populationProduct]

/-- Native list arithmetic and the Mathlib additive-monoid instance give
the same natural-number sum. Kept explicit at the port boundary. -/
theorem population_native_nat_list_sum (items : List Nat) :
    @List.sum Nat Nat.instAddCommMonoid.toAdd Nat.instAddCommMonoid.toZero items=
      @List.sum Nat instAddNat Zero.ofOfNat0 items := by
  induction items with
  | nil => rfl
  | cons head tail ih => simp only [List.sum_cons,ih]

theorem population_nat_listing_sum {A : Type u} [Finite A]
    (listing : ReducibleFlow.Formal.FiniteListing A) (weight : A → Nat) :
    populationSum weight=@List.sum Nat instAddNat Zero.ofOfNat0 (listing.elements.map weight) :=
  (listing_sum listing weight).trans (population_native_nat_list_sum _)

theorem population_int_single {A : Type u} [Finite A] [DecidableEq A] (chosen : A) (weight : Int) :
    populationSum (fun a => if a=chosen then weight else 0)=weight := by
  unfold populationSum
  simp

end ReducibleFlow.Statement
