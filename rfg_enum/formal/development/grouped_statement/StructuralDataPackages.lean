module
public import StructuralDataModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u w

theorem listing_elements_injective {A : Type u} :
    Function.Injective (FiniteListing.elements : FiniteListing A → List A) := by
  intro first second same
  cases first with | mk a uniqueA completeA =>
    cases second with | mk b uniqueB completeB =>
      dsimp at same
      cases same
      rfl

theorem setoid_relation_injective {A : Type u} :
    Function.Injective (fun setoid : Setoid A => setoid.r) := by
  intro first second same
  cases first with | mk a proofA =>
    cases second with | mk b proofB =>
      dsimp at same
      cases same
      rfl

theorem label_forward_injective {A : Type u} {B : Type w} :
    Function.Injective (fun labels : LabelIso A B => labels.forward) := by
  intro first second same
  change first.forward = second.forward at same
  have backward : first.backward = second.backward := by
    funext b
    calc
      first.backward b = first.backward (second.forward (second.backward b)) := by
        rw [second.right_inverse]
      _ = first.backward (first.forward (second.backward b)) := by rw [same]
      _ = second.backward b := first.left_inverse _
  cases first with | mk af ab al ar =>
    cases second with | mk bf bb bl br =>
      dsimp at same backward
      cases same
      cases backward
      rfl

theorem structural_data_package : StructuralDataSpecification.{u,w} := by
  constructor <;> intros <;> rfl

theorem fin_listing_output_native : FinListingOutput finListing := structural_data_package.{0,0}.fin
theorem fin_listing_output_unique (candidate : (n : Nat) → FiniteListing (Fin n))
    (specified : FinListingOutput candidate) : candidate = finListing := by
  funext n
  apply listing_elements_injective
  exact specified n

theorem orbit_setoid_output_native : OrbitSetoidOutput (@permutationOrbitSetoid.{u}) :=
  structural_data_package.{u,0}.orbit
theorem orbit_setoid_output_unique (candidate : OrbitSetoidValue.{u})
    (specified : OrbitSetoidOutput candidate) : @candidate = @permutationOrbitSetoid := by
  funext V action
  apply setoid_relation_injective
  exact specified action

theorem option_labels_output_native : OptionLabelsOutput (@protectedOptionLabels.{u,w}) :=
  structural_data_package.option
theorem option_labels_output_unique (candidate : OptionLabelsValue.{u,w})
    (specified : OptionLabelsOutput candidate) : @candidate = @protectedOptionLabels := by
  funext V W labels
  apply label_forward_injective
  exact specified labels

theorem rooted_setoid_output_native : RootedSetoidOutput (@rootedFamilySetoid.{u}) :=
  structural_data_package.{u,0}.rooted
theorem rooted_setoid_output_unique (candidate : RootedSetoidValue.{u})
    (specified : RootedSetoidOutput candidate) : @candidate = @rootedFamilySetoid := by
  funext V root P
  apply setoid_relation_injective
  exact specified root P

theorem scc_setoid_output_native : SCCSetoidOutput (@sccSetoid.{u}) :=
  structural_data_package.{u,0}.scc
theorem scc_setoid_output_unique (candidate : SCCSetoidValue.{u})
    (specified : SCCSetoidOutput candidate) : @candidate = @sccSetoid := by
  funext V E
  apply setoid_relation_injective
  exact specified E

theorem sigma_listing_output_native : SigmaListingOutput (@sigmaListing.{u,w}) :=
  structural_data_package.sigma
theorem sigma_listing_output_unique (candidate : SigmaListingValue.{u,w})
    (specified : SigmaListingOutput candidate) : @candidate = @sigmaListing := by
  funext A B first second
  apply listing_elements_injective
  exact specified first second

theorem pole_labels_output_native : PoleLabelsOutput (@barePoleAction) := structural_data_package.{0,0}.pole
theorem pole_labels_output_unique (candidate : PoleLabelsValue)
    (specified : PoleLabelsOutput candidate) : @candidate = @barePoleAction := by
  funext V action
  apply label_forward_injective
  exact specified action

theorem uee_setoid_output_native : UEESetoidOutput ueeSetoid := structural_data_package.{0,0}.uee
theorem uee_setoid_output_unique (candidate : UEESetoidValue)
    (specified : UEESetoidOutput candidate) : candidate = ueeSetoid := by
  funext V
  apply setoid_relation_injective
  exact specified V

theorem structural_data_constraints_iff : StructuralDataSpecification.{u,w} ↔
    FinListingOutput finListing ∧ OrbitSetoidOutput (@permutationOrbitSetoid.{u}) ∧
    OptionLabelsOutput (@protectedOptionLabels.{u,w}) ∧ RootedSetoidOutput (@rootedFamilySetoid.{u}) ∧
    SCCSetoidOutput (@sccSetoid.{u}) ∧ SigmaListingOutput (@sigmaListing.{u,w}) ∧
    PoleLabelsOutput (@barePoleAction) ∧ UEESetoidOutput ueeSetoid := by
  constructor
  · intro h
    exact ⟨h.fin, h.orbit, h.option, h.rooted, h.scc, h.sigma, h.pole, h.uee⟩
  · rintro ⟨a, b, c, d, e, f, g, h⟩
    exact ⟨a, b, c, d, e, f, g, h⟩

end ReducibleFlow.Statement
