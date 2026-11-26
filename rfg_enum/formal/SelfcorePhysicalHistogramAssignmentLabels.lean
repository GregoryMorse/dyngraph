module
public import SelfcoreLiteralNativeSourceSchedule
public import SelfcorePhysicalReverseCodes

@[expose] public section

/-! Source histogram plus its actual population assignment is a lossless
partition of ALL row-tag functions. No histogram or assignment is dropped. -/
namespace ReducibleFlow.Formal
open Classical

public theorem assignmentHistogram (q parts : Nat) (positive : 0<parts)
    (histogram : SelfcorePhysicalSourceHistogram q parts)
    (assignment : ColorPopulationAssignment (finListing q)
      (selfcorePhysicalHistogramReference q parts positive histogram)) :
    selfcorePhysicalHistogram (finListing q) parts assignment.val=histogram.val := by
  rw [← selfcore_physical_source_histogram_reference_WHOLE_exact q parts positive histogram]
  unfold selfcorePhysicalHistogram
  apply List.map_congr_left
  intro i _
  exact (assignment.property i).symm

noncomputable def selfcorePhysicalHistogramTagRecovery (q parts : Nat) (positive : 0<parts)
    (tag : Fin q → Fin parts) :
    (histogram : SelfcorePhysicalSourceHistogram q parts) ×
      ColorPopulationAssignment (finListing q) (selfcorePhysicalHistogramReference q parts positive histogram) := by
  let histogram : SelfcorePhysicalSourceHistogram q parts :=
    ⟨selfcorePhysicalHistogram (finListing q) parts tag,by
      simpa only [fin_listing_length] using selfcore_physical_histogram_ALL_assignments_source_iterator (finListing q) parts positive tag⟩
  have populations : ∀ i,(tagFiberListing (finListing q) (selfcorePhysicalHistogramReference q parts positive histogram) i).elements.length=
      (tagFiberListing (finListing q) tag i).elements.length := by
    have same := selfcore_physical_source_histogram_reference_WHOLE_exact q parts positive histogram
    change (finListing parts).elements.map (fun i => (tagFiberListing (finListing q)
      (selfcorePhysicalHistogramReference q parts positive histogram) i).elements.length)=
      (finListing parts).elements.map (fun i => (tagFiberListing (finListing q) tag i).elements.length) at same
    intro i
    exact (List.map_inj_left.mp same) i ((finListing parts).complete i)
  exact ⟨histogram,⟨tag,populations⟩⟩

public theorem tagErasureInjective (q parts : Nat) (positive : 0<parts)
    (first second : (histogram : SelfcorePhysicalSourceHistogram q parts) ×
      ColorPopulationAssignment (finListing q) (selfcorePhysicalHistogramReference q parts positive histogram))
    (tags : first.snd.val=second.snd.val) : first=second := by
  rcases first with ⟨firstHistogram,firstAssignment⟩
  rcases second with ⟨secondHistogram,secondAssignment⟩
  have left := assignmentHistogram q parts positive firstHistogram firstAssignment
  have right := assignmentHistogram q parts positive secondHistogram secondAssignment
  have histograms : firstHistogram=secondHistogram := Subtype.ext
    (left.symm.trans ((congrArg (selfcorePhysicalHistogram (finListing q) parts) tags).trans right))
  cases histograms
  exact congrArg (fun assignment => Sigma.mk firstHistogram assignment) (Subtype.ext tags)

noncomputable def selfcorePhysicalHistogramAssignmentLabels (q parts : Nat) (positive : 0<parts) :
    LabelIso ((histogram : SelfcorePhysicalSourceHistogram q parts) ×
      ColorPopulationAssignment (finListing q) (selfcorePhysicalHistogramReference q parts positive histogram))
      (Fin q → Fin parts) where
  forward := fun choice => choice.snd.val
  backward := selfcorePhysicalHistogramTagRecovery q parts positive
  left_inverse := fun choice => tagErasureInjective q parts positive _ choice rfl
  right_inverse := fun _ => rfl

theorem selfcore_physical_histogram_assignment_ALL_tags_recovered
    (q parts : Nat) (positive : 0<parts) (tag : Fin q → Fin parts) :
    (selfcorePhysicalHistogramTagRecovery q parts positive tag).snd.val=tag ∧
      (selfcorePhysicalHistogramTagRecovery q parts positive tag).fst.val=
        selfcorePhysicalHistogram (finListing q) parts tag := ⟨rfl,rfl⟩

noncomputable def selfcorePhysicalHistogramAssignmentPayloadLabels
    (q parts : Nat) (positive : 0<parts) (payload : (Fin q → Fin parts) → Type) :
  LabelIso ((choice : (histogram : SelfcorePhysicalSourceHistogram q parts) ×
      ColorPopulationAssignment (finListing q) (selfcorePhysicalHistogramReference q parts positive histogram)) ×
      payload choice.snd.val)
    ((tag : Fin q → Fin parts) × payload tag) where
  forward := fun choice => ⟨choice.fst.snd.val,choice.snd⟩
  backward := fun choice => ⟨selfcorePhysicalHistogramTagRecovery q parts positive choice.fst,choice.snd⟩
  left_inverse := fun choice => Sigma.ext
    ((selfcorePhysicalHistogramAssignmentLabels q parts positive).left_inverse choice.fst) (HEq.rfl)
  right_inverse := fun _ => rfl

end ReducibleFlow.Formal

