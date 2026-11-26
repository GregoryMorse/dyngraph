module
public import PermutationClassCentralizerCounting

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def permutationCentralizerRelabel (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (centralizer : PermutationCentralizer first) : PermutationCentralizer second :=
  ⟨labels.symm.trans (centralizer.val.trans labels), fun v =>
    (congrArg (fun vertex => labels.forward (centralizer.val.forward vertex))
      (conjugate_backward_commutes labels first second commutes v)).trans
      ((congrArg labels.forward (centralizer.property (labels.backward v))).trans
        (commutes (centralizer.val.forward (labels.backward v))))⟩

def permutationCentralizerRelabelLabels (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    LabelIso (PermutationCentralizer first) (PermutationCentralizer second) where
  forward := permutationCentralizerRelabel labels first second commutes
  backward := permutationCentralizerRelabel labels.symm second first
    (conjugate_backward_commutes labels first second commutes)
  left_inverse := by
    intro centralizer
    apply Subtype.ext
    apply label_iso_ext
    intro v
    simp only [permutationCentralizerRelabel, LabelIso.trans, LabelIso.symm, labels.left_inverse]
  right_inverse := by
    intro centralizer
    apply Subtype.ext
    apply label_iso_ext
    intro v
    simp only [permutationCentralizerRelabel, LabelIso.trans, LabelIso.symm, labels.right_inverse]

theorem permutation_centralizer_relabel_count (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    (permutationCentralizerListing source first).elements.length =
      (permutationCentralizerListing target second).elements.length := by
  let centers := permutationCentralizerRelabelLabels labels first second commutes
  exact bijection_listing_length (permutationCentralizerListing source first)
    (permutationCentralizerListing target second) centers.forward centers.backward centers.left_inverse centers.right_inverse

theorem permutation_inventory_weight_arithmetic_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    permutationCycleInventoryWeight vertices profile.multiplicity = arithmeticCycleClassWeight profile := by
  let target := numericCycleProfileVertexListing profile
  let canonical := numericCycleProfilePermutation profile
  have compatible : PermutationOrbitInventory vertices permutation = PermutationOrbitInventory target canonical :=
    same.trans (numeric_cycle_profile_permutation_inventory profile).symm
  let labels := actualCycleInventoryConjugacy vertices target permutation canonical compatible
  have commutes := actual_cycle_inventory_conjugacy_commutes vertices target permutation canonical compatible
  have size := (bijection_listing_length vertices target labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (numeric_cycle_profile_vertex_weight profile)
  have centers := (permutation_centralizer_relabel_count vertices target labels permutation canonical commutes).trans
    ((listing_length_independent (permutationCentralizerListing target canonical)
      (numericCycleCentralizerListing profile)).trans (numeric_cycle_centralizer_count profile))
  have total := permutation_class_times_centralizer vertices permutation
  rw [same, size, centers] at total
  unfold arithmeticCycleClassWeight
  rw [total, Nat.mul_div_cancel _ (numeric_cycle_centralizer_factor_positive profile)]

theorem permutation_inventory_weight_of_profile_size (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (size : vertices.elements.length = numericCycleProfileWeight profile) :
    permutationCycleInventoryWeight vertices profile.multiplicity = arithmeticCycleClassWeight profile := by
  let target := numericCycleProfileVertexListing profile
  let labels := equalSizeLabelIso vertices target (size.trans (numeric_cycle_profile_vertex_weight profile).symm)
  let canonical := numericCycleProfilePermutation profile
  let permutation := labels.trans (canonical.trans labels.symm)
  have commutes : ∀ v, labels.forward (permutation.forward v) = canonical.forward (labels.forward v) := by
    intro v
    exact labels.right_inverse (canonical.forward (labels.forward v))
  have inventory := (permutation_orbit_inventory_relabel vertices target labels permutation canonical commutes).trans
    (numeric_cycle_profile_permutation_inventory profile)
  exact permutation_inventory_weight_arithmetic_model vertices permutation profile inventory

theorem arithmetic_cycle_class_weight_divisibility (profile : NumericCycleProfile) :
    numericCycleCentralizerFactor profile ∣ Factorial (numericCycleProfileWeight profile) := by
  have total := permutation_class_times_centralizer (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile)
  have centers := (listing_length_independent
    (permutationCentralizerListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile))
    (numericCycleCentralizerListing profile)).trans (numeric_cycle_centralizer_count profile)
  rw [numeric_cycle_profile_vertex_weight, numeric_cycle_profile_permutation_inventory, centers,
    arithmetic_cycle_class_weight_model] at total
  exact ⟨arithmeticCycleClassWeight profile, total.trans (Nat.mul_comm _ _)⟩

end ReducibleFlow.Formal

