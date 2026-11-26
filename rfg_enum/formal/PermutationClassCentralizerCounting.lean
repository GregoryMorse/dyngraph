module
public import NumericCycleCentralizerFactors

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev PermutationCentralizer (permutation : LabelIso V V) :=
  {labels : LabelIso V V // ∀ v, labels.forward (permutation.forward v) = permutation.forward (labels.forward v)}

def permutationConjugate (labels permutation : LabelIso V V) : LabelIso V V :=
  labels.symm.trans (permutation.trans labels)

theorem permutation_conjugate_commutes (labels permutation : LabelIso V V) (v : V) :
    labels.forward (permutation.forward v) = (permutationConjugate labels permutation).forward (labels.forward v) := by
  change labels.forward (permutation.forward v) = labels.forward (permutation.forward (labels.backward (labels.forward v)))
  rw [labels.left_inverse]

theorem permutation_conjugate_model (labels first second : LabelIso V V)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    permutationConjugate labels first = second := by
  apply label_iso_ext
  intro v
  exact (commutes (labels.backward v)).trans (congrArg second.forward (labels.right_inverse v))

abbrev PermutationInventoryClass (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  TagFiber (PermutationOrbitInventory vertices) (PermutationOrbitInventory vertices permutation)

noncomputable def permutationInventoryClassTransport (vertices : FiniteListing V) (permutation : LabelIso V V)
    (member : PermutationInventoryClass vertices permutation) : LabelIso V V :=
  actualCycleInventoryConjugacy vertices vertices permutation member.val member.property.symm

theorem permutation_inventory_class_transport_commutes (vertices : FiniteListing V) (permutation : LabelIso V V)
    (member : PermutationInventoryClass vertices permutation) (v : V) :
    (permutationInventoryClassTransport vertices permutation member).forward (permutation.forward v) =
      member.val.forward ((permutationInventoryClassTransport vertices permutation member).forward v) :=
  actual_cycle_inventory_conjugacy_commutes vertices vertices permutation member.val member.property.symm v

def permutationLabelInventoryClass (vertices : FiniteListing V) (permutation labels : LabelIso V V) :
    PermutationInventoryClass vertices permutation :=
  ⟨permutationConjugate labels permutation,
    (permutation_orbit_inventory_relabel vertices vertices labels permutation
      (permutationConjugate labels permutation) (permutation_conjugate_commutes labels permutation)).symm⟩

noncomputable def permutationLabelCentralizer (vertices : FiniteListing V) (permutation labels : LabelIso V V) :
    PermutationCentralizer permutation :=
  ⟨labels.trans (permutationInventoryClassTransport vertices permutation
      (permutationLabelInventoryClass vertices permutation labels)).symm, fun v =>
    (congrArg (permutationInventoryClassTransport vertices permutation
      (permutationLabelInventoryClass vertices permutation labels)).backward
        (permutation_conjugate_commutes labels permutation v)).trans
      (conjugate_backward_commutes
        (permutationInventoryClassTransport vertices permutation
          (permutationLabelInventoryClass vertices permutation labels)) permutation
        (permutationLabelInventoryClass vertices permutation labels).val
        (permutation_inventory_class_transport_commutes vertices permutation
          (permutationLabelInventoryClass vertices permutation labels)) (labels.forward v))⟩

noncomputable def permutationClassCentralizerEncode (vertices : FiniteListing V) (permutation labels : LabelIso V V) :
    PermutationInventoryClass vertices permutation × PermutationCentralizer permutation :=
  (permutationLabelInventoryClass vertices permutation labels, permutationLabelCentralizer vertices permutation labels)

noncomputable def permutationClassCentralizerDecode (vertices : FiniteListing V) (permutation : LabelIso V V)
    (pair : PermutationInventoryClass vertices permutation × PermutationCentralizer permutation) : LabelIso V V :=
  pair.snd.val.trans (permutationInventoryClassTransport vertices permutation pair.fst)

theorem permutation_class_centralizer_decode_commutes (vertices : FiniteListing V) (permutation : LabelIso V V)
    (pair : PermutationInventoryClass vertices permutation × PermutationCentralizer permutation) (v : V) :
    (permutationClassCentralizerDecode vertices permutation pair).forward (permutation.forward v) =
      pair.fst.val.forward ((permutationClassCentralizerDecode vertices permutation pair).forward v) :=
  (congrArg (permutationInventoryClassTransport vertices permutation pair.fst).forward (pair.snd.property v)).trans
    (permutation_inventory_class_transport_commutes vertices permutation pair.fst (pair.snd.val.forward v))

theorem permutation_class_centralizer_decode_class (vertices : FiniteListing V) (permutation : LabelIso V V)
    (pair : PermutationInventoryClass vertices permutation × PermutationCentralizer permutation) :
    permutationLabelInventoryClass vertices permutation (permutationClassCentralizerDecode vertices permutation pair) = pair.fst :=
  Subtype.ext (permutation_conjugate_model (permutationClassCentralizerDecode vertices permutation pair)
    permutation pair.fst.val (permutation_class_centralizer_decode_commutes vertices permutation pair))

theorem permutation_class_centralizer_decode_encode (vertices : FiniteListing V) (permutation labels : LabelIso V V) :
    permutationClassCentralizerDecode vertices permutation
      (permutationClassCentralizerEncode vertices permutation labels) = labels := by
  apply label_iso_ext
  intro v
  exact (permutationInventoryClassTransport vertices permutation
    (permutationLabelInventoryClass vertices permutation labels)).right_inverse (labels.forward v)

theorem permutation_class_centralizer_encode_decode (vertices : FiniteListing V) (permutation : LabelIso V V)
    (pair : PermutationInventoryClass vertices permutation × PermutationCentralizer permutation) :
    permutationClassCentralizerEncode vertices permutation
      (permutationClassCentralizerDecode vertices permutation pair) = pair := by
  apply Prod.ext (permutation_class_centralizer_decode_class vertices permutation pair)
  apply Subtype.ext
  apply label_iso_ext
  intro v
  change (permutationInventoryClassTransport vertices permutation
    (permutationLabelInventoryClass vertices permutation
      (permutationClassCentralizerDecode vertices permutation pair))).backward
        ((permutationClassCentralizerDecode vertices permutation pair).forward v) = pair.snd.val.forward v
  rw [permutation_class_centralizer_decode_class]
  exact (permutationInventoryClassTransport vertices permutation pair.fst).left_inverse (pair.snd.val.forward v)

noncomputable def permutationClassCentralizerLabels (vertices : FiniteListing V) (permutation : LabelIso V V) :
    LabelIso (LabelIso V V) (PermutationInventoryClass vertices permutation × PermutationCentralizer permutation) where
  forward := permutationClassCentralizerEncode vertices permutation
  backward := permutationClassCentralizerDecode vertices permutation
  left_inverse := permutation_class_centralizer_decode_encode vertices permutation
  right_inverse := permutation_class_centralizer_encode_decode vertices permutation

noncomputable def permutationCentralizerListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (PermutationCentralizer permutation) :=
  subtypeListing (labelIsoListing vertices) _

theorem permutation_class_times_centralizer (vertices : FiniteListing V) (permutation : LabelIso V V) :
    Factorial vertices.elements.length =
      permutationCycleInventoryWeight vertices (PermutationOrbitInventory vertices permutation) *
        (permutationCentralizerListing vertices permutation).elements.length := by
  let classes := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices)
    (PermutationOrbitInventory vertices permutation)
  let centers := permutationCentralizerListing vertices permutation
  let labels := permutationClassCentralizerLabels vertices permutation
  have transported := bijection_listing_length (labelIsoListing vertices) (productListing classes centers)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [label_iso_listing_factorial] at transported
  exact transported.trans (listProduct_length classes.elements centers.elements)

theorem numeric_cycle_centralizer_factor_positive (profile : NumericCycleProfile) :
    0 < numericCycleCentralizerFactor profile := by
  rw [← numeric_cycle_centralizer_count]
  exact finite_listing_positive (numericCycleCentralizerListing profile)
    ⟨LabelIso.identity _, fun _ => rfl⟩

def arithmeticCycleClassWeight (profile : NumericCycleProfile) : Nat :=
  Factorial (numericCycleProfileWeight profile) / numericCycleCentralizerFactor profile

theorem arithmetic_cycle_class_weight_model (profile : NumericCycleProfile) :
    permutationCycleInventoryWeight (numericCycleProfileVertexListing profile) profile.multiplicity =
      arithmeticCycleClassWeight profile := by
  have total := permutation_class_times_centralizer (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile)
  have centers := (listing_length_independent
    (permutationCentralizerListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile))
    (numericCycleCentralizerListing profile)).trans (numeric_cycle_centralizer_count profile)
  rw [numeric_cycle_profile_vertex_weight, numeric_cycle_profile_permutation_inventory, centers] at total
  unfold arithmeticCycleClassWeight
  rw [total, Nat.mul_div_cancel _ (numeric_cycle_centralizer_factor_positive profile)]

end ReducibleFlow.Formal

