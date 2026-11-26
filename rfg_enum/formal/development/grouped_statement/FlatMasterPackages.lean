module
public import FlatMasterModels
public import RefinedDagPackages
public import TowerOriginalRawWholeSourceCallerPart05

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators
open Classical
universe u

theorem flat_master_core_native (size : Nat) : flatMasterCore size = FlatStrongNumber size := by
  cases size with
  | zero => rfl
  | succ n =>
    rw [flatMasterCore, flat_strong_formula_native]
    simp only [Int.toNat_natCast]
    rfl

theorem flat_master_cone_native (size : Nat) : flatMasterCone size = (flatMarkedConeNative size).toNat := by
  simp only [flatMasterCone, flatMarkedConeNative, native_int_prefix_eq_sum, single_source_table_native]

theorem flat_master_limbo_native (size pool : Nat) : flatMasterLimbo size pool = flatMarkedLimboNative size pool := by
  simp only [flatMasterLimbo, flatMarkedLimboNative, native_nat_prefix_eq_sum, dag_table_native]

theorem flat_master_shell_native (cone limbo pool : Nat) :
    flatMasterShell cone limbo pool = flatMarkedFixedCoreShellNative cone limbo pool := by
  rw [flatMasterShell, flatMarkedFixedCoreShellNative, flat_master_cone_native, flat_master_limbo_native]

theorem flat_master_product_native (core : Nat) (profile : List (Nat × Nat)) :
    flatMasterProduct core profile = flatMarkedRecursiveNativeProduct profile core := by
  induction profile with
  | nil => exact flat_master_core_native core
  | cons pair rest ih =>
    rcases pair with ⟨cone,limbo⟩
    rw [flatMasterProduct, flatMarkedRecursiveNativeProduct, ih, flat_master_shell_native]

theorem flat_master_multinomial_native (size : Nat) (parts : List Nat) :
    flatMasterMultinomial size parts = numericSequentialMultinomial size parts := by
  induction parts generalizing size with
  | nil => rfl
  | cons first rest ih =>
    rw [flatMasterMultinomial, numericSequentialMultinomial, native_binomial_eq_choose, ih]

theorem flat_master_groups_native (profile : List (Nat × Nat)) (core : Nat) :
    flatMasterGroups profile core = flatMarkedLabelGroups profile core := by
  cases profile <;> rfl

theorem flat_master_tails_native (size : Nat) : flatMasterTails size = flatMarkedShapeTails size := by
  induction size using Nat.strongRecOn with
  | ind size ih =>
    cases size with
    | zero => rw [flatMasterTails, flatMarkedShapeTails]
    | succ remaining =>
      rw [flatMasterTails, flatMarkedShapeTails]
      congr 1
      apply congrArg (fun f : Nat → List (List (Nat × Nat) × Nat) => (List.range remaining).flatMap f)
      funext cone
      apply congrArg (fun f : Nat → List (List (Nat × Nat) × Nat) => (List.range (remaining-cone)).flatMap f)
      funext limbo
      rw [ih (remaining-cone-limbo) (by omega)]

theorem flat_master_profiles_native (size : Nat) : flatMasterProfiles size = flatMarkedShapes size := by
  rw [flatMasterProfiles, flatMarkedShapes, flat_master_tails_native]

theorem flat_master_native (size : Nat) : flatMaster size = flatMarkedWholeShapeNative size := by
  simp only [flatMaster, flatMarkedWholeShapeNative, flat_master_profiles_native,
    flat_master_multinomial_native, flat_master_groups_native, flat_master_product_native]

theorem flat_master_package : FlatMasterSpecification.{u} := by
  constructor
  · intro size profile core
    rw [flat_master_profiles_native]
    exact flat_marked_shapes_mem_iff size profile core
  · intro size
    rw [flat_master_profiles_native]
    exact flat_marked_shapes_nodup size
  · intro size profile core member
    have shape := (flat_marked_shapes_mem_iff size profile core).mp
      ((flat_master_profiles_native size) ▸ member)
    rw [flat_master_multinomial_native, flat_master_groups_native]
    have factors : Factorial = Nat.factorial := funext native_factorial_eq
    simpa only [factors] using
      numeric_sequential_multinomial_scaled _ _ (flat_marked_label_groups_budget size profile core shape)
  · intro V vertices entry second different
    rw [flat_master_native]
    exact (native_card_eq_nat_card ⟨flatMarkedWholeValidGraphListing vertices entry second⟩).symm.trans
      (flat_marked_WHOLE_original_native_shape_sum vertices different)
  · intro size pool
    rw [flat_master_limbo_native]
    exact (native_card_eq_nat_card ⟨flatMarkedLimboListing (finListing size) (finListing pool)⟩).symm.trans
      (flat_marked_limbo_native_count size pool)
  · intro size
    rw [flat_master_cone_native]
    exact (native_card_eq_nat_card
      ⟨flatMarkedConeListing (sumListing unitListing (finListing size)) (.inl ())⟩).symm.trans
      (flat_marked_cone_native_nat_count size)
  · constructor <;> simp [flatMaster, flatMasterProfiles, flatMasterTails]

end ReducibleFlow.Statement
