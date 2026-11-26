module
public import PopulationKernelModels
public import ColorPopulationRealizer
public import ColorPopulationWeightedCells
public import NumericWeightedPopulationGrouping

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v

/-- The common arithmetic coefficient is exactly the existing numeric
coefficient under every complete listing, with no ordering hypothesis. -/
theorem population_multinomial_native {I : Type u} [Finite I]
    (classes : FiniteListing I) (total : Nat) (counts : I → Nat) :
    populationMultinomial total counts=
      numericColorPopulationCoefficient total classes.elements counts := by
  unfold populationMultinomial numericColorPopulationCoefficient
  rw [listing_sum classes,listing_product classes]
  simp only [native_factorial_eq]

/-- Realizability is precisely the arithmetic total test, including empty
source/alphabet cases; no existence search is needed by the kernel. -/
theorem population_multinomial_assignment {V : Type u} {I : Type v} [Finite I]
    (vertices : FiniteListing V) (classes : FiniteListing I)
    (counts : ColorPopulationVector vertices I) :
    populationMultinomial vertices.elements.length (fun i => (counts i).val)=
      colorPopulationVectorCoefficient vertices classes counts := by
  rw [population_multinomial_native classes,
    color_population_vector_coefficient_numeric]

/-- Literal all-vector evaluation, before grouping any observation. -/
theorem population_kernel_vectors {V : Type u} {I : Type v} [Finite I]
    (vertices : FiniteListing V) (classes : FiniteListing I)
    (cellWeight : I → Nat) (observe : (I → Nat) → Int) :
    populationKernel vertices.elements.length cellWeight observe=
      ((colorPopulationVectorListing vertices classes).elements.map (fun counts =>
        (colorPopulationVectorCoefficient vertices classes counts : Int) *
          (colorPopulationCellProduct classes vertices cellWeight counts : Int) *
            observe (fun i => (counts i).val))).sum := by
  unfold populationKernel
  rw [listing_sum (colorPopulationVectorListing vertices classes)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  rw [population_multinomial_assignment vertices classes,
    listing_product classes,Nat.cast_mul]
  rfl

/-- Full weighted multinomial theorem. Any integer observation of the
complete cell histogram is retained, so this is also valid for joint degree,
return-shot and continuation statistics rather than only their marginals. -/
theorem population_kernel_assignments {V : Type u} {I : Type v} [Finite I]
    (vertices : FiniteListing V) (classes : FiniteListing I)
    (cellWeight : I → Nat) (observe : (I → Nat) → Int) :
    populationKernel vertices.elements.length cellWeight observe=
      ((generalPiListing vertices (fun _ => classes)).elements.map (fun tags =>
        (vertices.elements.map (fun vertex => (cellWeight (tags vertex) : Int))).prod *
          observe (fun i => (colorPopulationVector vertices tags i).val))).sum := by
  rw [population_kernel_vectors vertices classes]
  exact (color_population_weighted_cells_grouping vertices classes cellWeight
    (fun counts => observe (fun i => (counts i).val))).symm

/-- Restricting to correct-total rows gives the old composition-only
kernel, under an arbitrary observation of the complete population. -/
theorem population_kernel_rows {I : Type u} [Finite I] [DecidableEq I]
    (classes : FiniteListing I) (total : Nat)
    (cellWeight : I → Nat) (observe : (I → Nat) → Int) :
    populationKernel total cellWeight observe=
      populationSum (fun row : NumericPopulationRow total classes =>
        (numericWeightedPopulationRowWeight total classes cellWeight row : Int) *
          observe (fun i => (row.val i).val)) := by
  rw [listing_sum (numericPopulationRowListing total classes)]
  have first := population_kernel_assignments (finListing total) classes cellWeight observe
  have second := numeric_weighted_population_assignments_grouping
    (finListing total) classes cellWeight
    (fun row => observe (fun i => (row i).val))
  let numeric : Nat → Int := fun n =>
    ((numericPopulationRowListing n classes).elements.map (fun row =>
      (numericWeightedPopulationRowWeight n classes cellWeight row : Int)*
        observe (fun i => (row.val i).val))).sum
  have joined : populationKernel (finListing total).elements.length cellWeight observe=
      numeric (finListing total).elements.length := first.trans second
  exact Eq.mp (congrArg (fun n => populationKernel n cellWeight observe=numeric n)
    (fin_listing_length total)) joined

/-- Scalar multiplication commutes with a finite population sum. -/
theorem population_sum_scale {A : Type u} [Finite A] (factor : Int) (weight : A → Int) :
    populationSum (fun a => factor*weight a)=factor*populationSum weight := by
  unfold populationSum
  exact (Finset.mul_sum _ _ _).symm

/-- One row's factorial quotient is the exact original sequential
binomial coefficient, including zero components. -/
theorem population_row_coefficient {I : Type u} (classes : FiniteListing I)
    (total : Nat) (row : NumericPopulationRow total classes) :
    numericSequentialMultinomial total (classes.elements.map (fun i => (row.val i).val))=
      numericColorPopulationCoefficient total classes.elements (fun i => (row.val i).val) := by
  have result := numeric_population_sequential_coefficient_exact total classes.elements
    (fun i => (row.val i).val)
  simpa only [numericPopulationSequentialCoefficient,ite_eq_left row.property] using result

end ReducibleFlow.Statement
