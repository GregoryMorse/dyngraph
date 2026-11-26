module
public import SelfcorePhysicalReverseRetainedRows

@[expose] public section

/-! Complete arbitrary-length physical reverse codes. Each node stores the
literal emitted histogram, actual assignment/matrix branch, and complete
code on the surviving physical rows. No graph correctness field or prefix
bound is used; all recursive calls exhaust a genuine source context. -/
namespace ReducibleFlow.Formal
open Classical

abbrev SelfcorePhysicalSourceHistogram (q parts : Nat) :=
  {row : List Nat // row∈standaloneValidHeaderSelfcoreHists q parts}

noncomputable def selfcorePhysicalSourceHistogramListing (q parts : Nat) (positive : 0<parts) :
    FiniteListing (SelfcorePhysicalSourceHistogram q parts) where
  elements := (standaloneValidHeaderSelfcoreHists q parts).attach
  nodup := by
    have mapped : ((standaloneValidHeaderSelfcoreHists q parts).attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]
      exact standalone_valid_header_selfcore_hists_positive_nodup q parts positive
    exact List.Pairwise.of_map Subtype.val (fun a b different same => different (congrArg Subtype.val same)) mapped
  complete row := List.mem_attach _ _

noncomputable def selfcorePhysicalHistogramReference (q parts : Nat) (positive : 0<parts)
    (histogram : SelfcorePhysicalSourceHistogram q parts) : Fin q → Fin parts :=
  Classical.choose (selfcore_actual_histogram_ALL_rows_WHOLE_physical_assignment_fibers
    (finListing q) parts positive histogram.val (by simpa only [fin_listing_length] using histogram.property))

theorem selfcore_physical_source_histogram_reference_WHOLE_exact (q parts : Nat) (positive : 0<parts)
    (histogram : SelfcorePhysicalSourceHistogram q parts) :
    selfcorePhysicalHistogram (finListing q) parts (selfcorePhysicalHistogramReference q parts positive histogram)=histogram.val :=
  (Classical.choose_spec (selfcore_actual_histogram_ALL_rows_WHOLE_physical_assignment_fibers
    (finListing q) parts positive histogram.val (by simpa only [fin_listing_length] using histogram.property))).1

noncomputable def SelfcorePhysicalReverseCode : (frames : List (List Nat × Nat)) →
    (D : Type) → FiniteListing D → (D → Fin frames.length) → Type
  | [],_D,_rows,_assignment => Unit
  | entry::rest,D,rows,assignment =>
    (histogram : SelfcorePhysicalSourceHistogram (entry.1.headD 0) (rest.length+1)) ×
    (branch : {choice : ((tag : ColorPopulationAssignment (finListing (entry.1.headD 0))
      (selfcorePhysicalHistogramReference (entry.1.headD 0) (rest.length+1) (by omega) histogram)) ×
        ExitLiftEdges (Fin entry.2) (Sum D (Fin (entry.1.headD 0)))
          (fun a => ¬ (Sum.elim assignment tag.val a).val<rest.length)) //
      standaloneValidHeaderSelfcoreReverseGuard rest
        (selectionSize (sumListing rows (finListing (entry.1.headD 0))).elements
          (fun a => (Sum.elim assignment choice.fst.val a).val<rest.length))=true}) ×
    SelfcorePhysicalReverseCode rest _
      (selfcorePhysicalReverseRetainedRows (sumListing rows (finListing (entry.1.headD 0))) rest.length
        (Sum.elim assignment branch.val.fst.val))
      (selfcorePhysicalReverseRetainedAssignment rest.length (Sum.elim assignment branch.val.fst.val))
termination_by structural frames => frames

noncomputable def selfcorePhysicalReverseCodeListing : (frames : List (List Nat × Nat)) →
    (D : Type) → (rows : FiniteListing D) → (assignment : D → Fin frames.length) →
      FiniteListing (SelfcorePhysicalReverseCode frames D rows assignment)
  | [],_D,_rows,_assignment => unitListing
  | entry::rest,D,rows,assignment =>
    sigmaListing (selfcorePhysicalSourceHistogramListing (entry.1.headD 0) (rest.length+1) (by omega)) (fun histogram =>
      sigmaListing (selfcorePhysicalGuardedReverseBranchListing rows (finListing (entry.1.headD 0)) (finListing entry.2) rest.length assignment
        (selfcorePhysicalHistogramReference (entry.1.headD 0) (rest.length+1) (by omega) histogram) rest) (fun branch =>
        selfcorePhysicalReverseCodeListing rest _
          (selfcorePhysicalReverseRetainedRows (sumListing rows (finListing (entry.1.headD 0))) rest.length
            (Sum.elim assignment branch.val.fst.val))
          (selfcorePhysicalReverseRetainedAssignment rest.length (Sum.elim assignment branch.val.fst.val))))
termination_by structural frames => frames

public theorem sigmaConstantInteger {A : Type} {B : A → Type}
    (first : FiniteListing A) (fibers : ∀ a,FiniteListing (B a)) (value : Int)
    (counts : ∀ a,(finiteCardinality ⟨fibers a⟩ : Int)=value) :
    (finiteCardinality ⟨sigmaListing first fibers⟩ : Int)=value*(finiteCardinality ⟨first⟩ : Int) := by
  have summed := weighted_sigma_sum_integer first fibers (fun _ => (1 : Int))
  rw [finite_listing_ones_integer] at summed
  simp only [finite_listing_ones_integer] at summed
  have terms : first.elements.map (fun a => (finiteCardinality ⟨fibers a⟩ : Int))=first.elements.map (fun _ => value) := by
    apply List.map_congr_left
    intro a _; exact counts a
  rw [terms,finite_listing_constant_integer] at summed
  exact summed

theorem selfcore_physical_reverse_CODES_WHOLE_actual_raw_evaluator_count
    (frames : List (List Nat × Nat)) (D : Type) (rows : FiniteListing D) (assignment : D → Fin frames.length) :
    (finiteCardinality ⟨selfcorePhysicalReverseCodeListing frames D rows assignment⟩ : Int)=
      standaloneValidHeaderSelfcoreRawReverse frames (selfcorePhysicalHistogram rows frames.length assignment) := by
  induction frames generalizing D with
  | nil =>
    change (finiteCardinality ⟨unitListing⟩ : Int)=1
    rw [cardinality_from_listing _ unitListing]
    rfl
  | cons entry rest ih =>
    let q := entry.1.headD 0
    let boundary := selfcorePhysicalHistogram rows (rest.length+1) assignment
    let histograms := selfcorePhysicalSourceHistogramListing q (rest.length+1) (by omega)
    let reference := fun h : SelfcorePhysicalSourceHistogram q (rest.length+1) =>
      selfcorePhysicalHistogramReference q (rest.length+1) (by omega) h
    let branches := fun h => selfcorePhysicalGuardedReverseBranchListing rows (finListing q) (finListing entry.2) rest.length assignment (reference h) rest
    let tails := fun h (branch : {choice : ((tag : ColorPopulationAssignment (finListing q) (reference h)) ×
      ExitLiftEdges (Fin entry.2) (Sum D (Fin q)) (fun a => ¬ (Sum.elim assignment tag.val a).val<rest.length)) //
      standaloneValidHeaderSelfcoreReverseGuard rest (selectionSize (sumListing rows (finListing q)).elements
        (fun a => (Sum.elim assignment choice.fst.val a).val<rest.length))=true}) => selfcorePhysicalReverseCodeListing rest _
      (selfcorePhysicalReverseRetainedRows (sumListing rows (finListing q)) rest.length (Sum.elim assignment branch.val.fst.val))
      (selfcorePhysicalReverseRetainedAssignment rest.length (Sum.elim assignment branch.val.fst.val))
    let nextBoundary := fun h : List Nat => List.zipWith (·+·) boundary.dropLast h.dropLast
    let optional := fun h : List Nat => boundary.dropLast.sum+q-h.getLastD 0
    let mandatory := fun h : List Nat => boundary.getLastD 0+h.getLastD 0
    let step := fun h : List Nat => if standaloneValidHeaderSelfcoreReverseGuard rest (optional h)=true then
      (standaloneValidHeaderSelfcoreHistWeight q h : Int)*standaloneValidHeaderSelfcoreLift entry.2 (optional h) (mandatory h)*
        standaloneValidHeaderSelfcoreRawReverse rest (nextBoundary h) else 0
    have referenceHistogram : ∀ h,selfcorePhysicalHistogram (finListing q) (rest.length+1) (reference h)=h.val :=
      fun h => selfcore_physical_source_histogram_reference_WHOLE_exact q (rest.length+1) (by omega) h
    have fiberCount : ∀ h : SelfcorePhysicalSourceHistogram q (rest.length+1),
        (finiteCardinality ⟨sigmaListing (branches h) (tails h)⟩ : Int)=step h.val := by
      intro h
      have tailCount : ∀ branch,(finiteCardinality ⟨tails h branch⟩ : Int)=
          standaloneValidHeaderSelfcoreRawReverse rest (nextBoundary h.val) := by
        intro branch
        have counted := ih _
          (selfcorePhysicalReverseRetainedRows (sumListing rows (finListing q)) rest.length (Sum.elim assignment branch.val.fst.val))
          (selfcorePhysicalReverseRetainedAssignment rest.length (Sum.elim assignment branch.val.fst.val))
        rw [selfcore_physical_reverse_actual_retained_next_state_histogram,referenceHistogram h] at counted
        exact counted
      have counted := sigmaConstantInteger (branches h) (tails h)
        (standaloneValidHeaderSelfcoreRawReverse rest (nextBoundary h.val)) tailCount
      have branchCount := selfcore_physical_reverse_WHOLE_guarded_branch_actual_count rows (finListing q) (finListing entry.2)
        rest.length assignment (reference h) rest
      rw [fin_listing_length,fin_listing_length,referenceHistogram h] at branchCount
      rw [branchCount] at counted
      change (_ : Int)=standaloneValidHeaderSelfcoreRawReverse rest (nextBoundary h.val)*
        (if standaloneValidHeaderSelfcoreReverseGuard rest (optional h.val)=true then
          (standaloneValidHeaderSelfcoreHistWeight q h.val : Int)*
            standaloneValidHeaderSelfcoreLift entry.2 (optional h.val) (mandatory h.val) else 0) at counted
      unfold step
      by_cases accepted : standaloneValidHeaderSelfcoreReverseGuard rest (optional h.val)=true
      · simpa only [ite_eq_left accepted,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using counted
      · simpa only [ite_eq_right accepted,Int.mul_zero] using counted
    have summed := weighted_sigma_sum_integer histograms (fun h => sigmaListing (branches h) (tails h)) (fun _ => (1 : Int))
    rw [finite_listing_ones_integer] at summed
    simp only [finite_listing_ones_integer] at summed
    have terms : histograms.elements.map (fun h => (finiteCardinality ⟨sigmaListing (branches h) (tails h)⟩ : Int))=
        histograms.elements.map (fun h => step h.val) := by
      apply List.map_congr_left; intro h _; exact fiberCount h
    rw [terms] at summed
    have histogramTerms : histograms.elements.map (fun h => step h.val)=
        (standaloneValidHeaderSelfcoreHists q (rest.length+1)).map step := by
      have mapped := congrArg (List.map step) (List.attach_map_subtype_val (standaloneValidHeaderSelfcoreHists q (rest.length+1)))
      simpa only [histograms,selfcorePhysicalSourceHistogramListing,List.map_map,Function.comp_def] using mapped
    rw [histogramTerms] at summed
    change (finiteCardinality ⟨sigmaListing histograms (fun h => sigmaListing (branches h) (tails h))⟩ : Int)=_
    rw [summed]
    conv => rhs; rw [standaloneValidHeaderSelfcoreRawReverse]
    simp only [standaloneValidHeaderSelfcoreHistOptions,List.map_map,Function.comp_def]
    apply congrArg (fun f => ((standaloneValidHeaderSelfcoreHists q (rest.length+1)).map f).sum)
    funext h
    change step h=(if standaloneValidHeaderSelfcoreReverseGuard rest (optional h)=true then
      if standaloneValidHeaderSelfcoreLift entry.2 (optional h) (mandatory h)≠0 then
        (standaloneValidHeaderSelfcoreHistWeight q h : Int)*standaloneValidHeaderSelfcoreLift entry.2 (optional h) (mandatory h)*
          standaloneValidHeaderSelfcoreRawReverse rest (nextBoundary h) else 0 else 0)
    unfold step optional mandatory nextBoundary
    by_cases accepted : standaloneValidHeaderSelfcoreReverseGuard rest (boundary.dropLast.sum+q-h.getLastD 0)=true
    · simp only [ite_eq_left accepted]
      by_cases nonzero : standaloneValidHeaderSelfcoreLift entry.2
          (boundary.dropLast.sum+q-h.getLastD 0) (boundary.getLastD 0+h.getLastD 0)≠0
      · rw [ite_eq_left nonzero]
      · simp only [not_not] at nonzero
        rw [nonzero]
        simp
    · simp only [ite_eq_right accepted]

public theorem emptyHistogram (parts : Nat) :
    selfcorePhysicalHistogram (finListing 0) parts (fun a => Fin.elim0 a)=List.replicate parts 0 := by
  have zero : ∀ i : Fin parts,(tagFiberListing (finListing 0) (fun a => Fin.elim0 a) i).elements.length=0 := by
    intro i
    have counted := selection_size_listing (finListing 0) (fun a => (Fin.elim0 a : Fin parts)=i)
    exact counted.trans (show selectionSize (finListing 0).elements (fun a => (Fin.elim0 a : Fin parts)=i)=0 from rfl)
  unfold selfcorePhysicalHistogram
  have terms : (finListing parts).elements.map (fun i => (tagFiberListing (finListing 0) (fun a => Fin.elim0 a) i).elements.length)=
      (finListing parts).elements.map (fun _ => 0) := by
    apply List.map_congr_left; intro i _; exact zero i
  rw [terms]
  have constant : ∀ xs : List (Fin parts),xs.map (fun _ => 0)=List.replicate xs.length 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons first rest ih => simp only [List.map_cons,List.length_cons,List.replicate_succ,ih]
  rw [constant,fin_listing_length]

theorem selfcore_physical_reverse_CODES_WHOLE_actual_fsum_initial_count
    (qgts : List (List Nat)) (degrees : List Nat) :
    (finiteCardinality ⟨selfcorePhysicalReverseCodeListing (qgts.zip degrees).reverse (Fin 0)
      (finListing 0) (fun a => Fin.elim0 a)⟩ : Int)=standaloneValidHeaderSelfcoreFsumRaw qgts degrees := by
  rw [selfcore_physical_reverse_CODES_WHOLE_actual_raw_evaluator_count,emptyHistogram]
  simp only [standaloneValidHeaderSelfcoreFsumRaw,List.length_reverse]

theorem selfcore_physical_reverse_CODES_WHOLE_actual_packed_fsum_count
    (n : Nat) (qgts : List (List Nat)) (degrees : List Nat)
    (budget : standaloneValidHeaderSelfcorePrefixQMass (qgts.zip degrees)≤n) :
    (finiteCardinality ⟨selfcorePhysicalReverseCodeListing (qgts.zip degrees).reverse (Fin 0)
      (finListing 0) (fun a => Fin.elim0 a)⟩ : Int)=standaloneValidHeaderSelfcoreFsumPacked (n+1) qgts degrees := by
  rw [standalone_valid_header_selfcore_FULL_fsum_code_zero_raw_packed_equal n qgts degrees budget]
  exact selfcore_physical_reverse_CODES_WHOLE_actual_fsum_initial_count qgts degrees

end ReducibleFlow.Formal

