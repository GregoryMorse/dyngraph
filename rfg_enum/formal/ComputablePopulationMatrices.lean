module
public import NumericPopulationCompositions
public import FinitePiBoundary
public import WeightedSelectionSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {A : Type u} {B : A → Type w} {I : Type z}

/-- Complete dependent-product enumeration with explicit fallback and no
choice operation in the executable listing. -/
def computablePiListing [DecidableEq A] (domain : FiniteListing A)
    (fibers : ∀ a, FiniteListing (B a)) (fallback : ∀ a, B a) : FiniteListing (∀ a, B a) where
  elements := piCandidates (fun a => (fibers a).elements) fallback domain.elements
  nodup := piCandidates_nodup _ _ domain.nodup (fun a => (fibers a).nodup)
  complete := by
    intro f
    obtain ⟨g, member, agrees⟩ := piCandidates_cover (fun a => (fibers a).elements)
      fallback (fun a => (fibers a).complete) domain.elements f
    have same : g = f := funext (fun a => agrees a (domain.complete a))
    exact same ▸ member

theorem computable_pi_listing_length [DecidableEq A] (domain : FiniteListing A)
    (fibers : ∀ a, FiniteListing (B a)) (fallback : ∀ a, B a) :
    (computablePiListing domain fibers fallback).elements.length =
      (domain.elements.map (fun a => (fibers a).elements.length)).prod :=
  piCandidates_length _ _ _

abbrev NumericPopulationMatrix (populations : A → Nat) (I : Type z) :=
  ∀ a, NumericPopulationVector (populations a) I

abbrev NumericPopulationMatrixRows (populations : A → Nat) (classes : FiniteListing I) :=
  ∀ a, NumericPopulationRow (populations a) classes

def NumericPopulationMatrixValid (populations : A → Nat) (classes : FiniteListing I)
    (matrix : NumericPopulationMatrix populations I) : Prop :=
  ∀ a, (classes.elements.map (fun i => (matrix a i).val)).sum = populations a

def numericPopulationRowsMatrix (populations : A → Nat) (classes : FiniteListing I)
    (rows : NumericPopulationMatrixRows populations classes) : NumericPopulationMatrix populations I :=
  fun a => (rows a).val

def numericPopulationRowsSupported (populations : A → Nat) (classes : FiniteListing I)
    (rows : NumericPopulationMatrixRows populations classes) :
    {matrix : NumericPopulationMatrix populations I // NumericPopulationMatrixValid populations classes matrix} :=
  ⟨numericPopulationRowsMatrix populations classes rows, fun a => (rows a).property⟩

def numericPopulationSupportedRows (populations : A → Nat) (classes : FiniteListing I)
    (matrix : {matrix : NumericPopulationMatrix populations I //
      NumericPopulationMatrixValid populations classes matrix}) :
    NumericPopulationMatrixRows populations classes := fun a => ⟨matrix.val a, matrix.property a⟩

theorem numeric_population_supported_rows_inverse (populations : A → Nat) (classes : FiniteListing I)
    (rows : NumericPopulationMatrixRows populations classes) :
    numericPopulationSupportedRows populations classes
      (numericPopulationRowsSupported populations classes rows) = rows := by
  funext a
  exact Subtype.ext rfl

theorem numeric_population_rows_supported_inverse (populations : A → Nat) (classes : FiniteListing I)
    (matrix : {matrix : NumericPopulationMatrix populations I //
      NumericPopulationMatrixValid populations classes matrix}) :
    numericPopulationRowsSupported populations classes
      (numericPopulationSupportedRows populations classes matrix) = matrix := Subtype.ext rfl

def numericPopulationMatrixSupportLabels (populations : A → Nat) (classes : FiniteListing I) :
    LabelIso {matrix : NumericPopulationMatrix populations I //
      NumericPopulationMatrixValid populations classes matrix}
      (NumericPopulationMatrixRows populations classes) where
  forward := numericPopulationSupportedRows populations classes
  backward := numericPopulationRowsSupported populations classes
  left_inverse := numeric_population_rows_supported_inverse populations classes
  right_inverse := numeric_population_supported_rows_inverse populations classes

/-- Only correct-total rows are generated: Cartesian products of the
production weak compositions, rather than all bounded count vectors. -/
def numericPopulationMatrixRowsListing [DecidableEq A] [DecidableEq I]
    (domain : FiniteListing A) (populations : A → Nat) (classes : FiniteListing I)
    (fallback : NumericPopulationMatrixRows populations classes) :
    FiniteListing (NumericPopulationMatrixRows populations classes) :=
  computablePiListing domain (fun a => numericPopulationRowListing (populations a) classes) fallback

theorem numeric_population_matrix_rows_listing_length [DecidableEq A] [DecidableEq I]
    (domain : FiniteListing A) (populations : A → Nat) (classes : FiniteListing I)
    (fallback : NumericPopulationMatrixRows populations classes) :
    (numericPopulationMatrixRowsListing domain populations classes fallback).elements.length =
      (domain.elements.map (fun a => (numericWeakCompositions classes.elements.length (populations a)).length)).prod := by
  rw [numericPopulationMatrixRowsListing, computable_pi_listing_length]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a _
  exact numeric_population_row_listing_length (populations a) classes

/-- Exact removal of impossible matrices for any signed continuation.
The support condition concerns the weight, not separability of the value. -/
theorem numeric_population_matrix_supported_sum [DecidableEq A] [DecidableEq I]
    (domain : FiniteListing A) (populations : A → Nat) (classes : FiniteListing I)
    (fallback : NumericPopulationMatrixRows populations classes)
    (allMatrices : FiniteListing (NumericPopulationMatrix populations I))
    (weight : NumericPopulationMatrix populations I → Int)
    (zeroOutside : ∀ matrix, ¬ NumericPopulationMatrixValid populations classes matrix → weight matrix = 0) :
    (allMatrices.elements.map weight).sum =
      ((numericPopulationMatrixRowsListing domain populations classes fallback).elements.map
        (fun rows => weight (numericPopulationRowsMatrix populations classes rows))).sum := by
  classical
  let valid := NumericPopulationMatrixValid populations classes
  have screened : (allMatrices.elements.map weight).sum =
      (allMatrices.elements.map (fun matrix => if valid matrix then weight matrix else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro matrix _
    by_cases supported : valid matrix
    · rw [if_pos supported]
    · rw [if_neg supported, zeroOutside matrix supported]
  have restricted := weighted_subtype_sum_integer allMatrices valid weight
  have relabeled := weighted_sum_relabel_integer (subtypeListing allMatrices valid)
    (numericPopulationMatrixRowsListing domain populations classes fallback)
    (numericPopulationMatrixSupportLabels populations classes)
    (fun matrix => weight matrix.val)
    (fun rows => weight (numericPopulationRowsMatrix populations classes rows))
    (fun _ => rfl)
  exact screened.trans (restricted.symm.trans relabeled)

/-- The analogous composition-only restriction for one row. -/
theorem numeric_population_row_supported_sum [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (allRows : FiniteListing (NumericPopulationVector total I))
    (weight : NumericPopulationVector total I → Int)
    (zeroOutside : ∀ counts, (classes.elements.map (fun i => (counts i).val)).sum ≠ total → weight counts = 0) :
    (allRows.elements.map weight).sum =
      ((numericPopulationRowListing total classes).elements.map (fun counts => weight counts.val)).sum := by
  classical
  let valid := fun counts : NumericPopulationVector total I =>
    (classes.elements.map (fun i => (counts i).val)).sum = total
  have screened : (allRows.elements.map weight).sum =
      (allRows.elements.map (fun counts => if valid counts then weight counts else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro counts _
    by_cases supported : valid counts
    · rw [if_pos supported]
    · rw [if_neg supported, zeroOutside counts supported]
  have restricted := weighted_subtype_sum_integer allRows valid weight
  let identity : LabelIso (NumericPopulationRow total classes) (NumericPopulationRow total classes) :=
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  have relabeled := weighted_sum_relabel_integer (subtypeListing allRows valid)
    (numericPopulationRowListing total classes) identity
    (fun counts => weight counts.val) (fun counts => weight counts.val) (fun _ => rfl)
  exact screened.trans (restricted.symm.trans relabeled)

end ReducibleFlow.Formal

