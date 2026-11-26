module
public import FocusMarkedCounting
public import ActualFlatSeries

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

abbrev UpRootFocusAssembly (V : Type u) (root : V) :=
  {assembly : FocusAssembly V // assembly.val.fst.val root = none}

noncomputable def upRootFocusListing (vertices : FiniteListing V) (root : V) :
    FiniteListing (UpRootFocusAssembly V root) := subtypeListing (focusAssemblyListing vertices) _

def transportUpRootAssembly (iso : LabelIso V W) (root : V)
    (data : UpRootFocusAssembly V root) : UpRootFocusAssembly W (iso.forward root) :=
  ⟨transportFocusAssembly iso data.val, by
    change Option.map iso.forward (data.val.val.fst.val (iso.backward (iso.forward root))) = none
    rw [iso.left_inverse, data.property]
    rfl⟩

def transportUpRootBack (iso : LabelIso V W) (root : V)
    (data : UpRootFocusAssembly W (iso.forward root)) : UpRootFocusAssembly V root :=
  ⟨transportFocusAssembly iso.symm data.val, by
    change Option.map iso.backward (data.val.val.fst.val (iso.forward root)) = none
    rw [data.property]
    rfl⟩

theorem up_root_assembly_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (root : V) :
    finiteCardinality ⟨upRootFocusListing source root⟩ =
      finiteCardinality ⟨upRootFocusListing target (iso.forward root)⟩ := by
  apply cardinality_bijection _ _ (transportUpRootAssembly iso root) (transportUpRootBack iso root)
  · intro data
    exact Subtype.ext (focus_assembly_transport_roundtrip iso data.val)
  · intro data
    exact Subtype.ext (focus_assembly_transport_roundtrip iso.symm data.val)

theorem up_root_assembly_count_equal_size (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) (root : V) (other : W) :
    finiteCardinality ⟨upRootFocusListing source root⟩ =
      finiteCardinality ⟨upRootFocusListing target other⟩ := by
  have moved := up_root_assembly_count_relabel source target
    (equalSizeRootedLabelIso source target same root other) root
  rw [equal_size_rooted_labels source target same] at moved
  exact moved

def rootMarkedFocusToSigma (data : RootMarkedFocusAssembly V) :
    Sigma (fun root : V => UpRootFocusAssembly V root) :=
  ⟨data.val.snd, ⟨data.val.fst, data.property⟩⟩

def rootMarkedFocusFromSigma (data : Sigma (fun root : V => UpRootFocusAssembly V root)) :
    RootMarkedFocusAssembly V := ⟨(data.snd.val, data.fst), data.snd.property⟩

theorem root_marked_focus_sigma_back (data : RootMarkedFocusAssembly V) :
    rootMarkedFocusFromSigma (rootMarkedFocusToSigma data) = data := by
  apply Subtype.ext
  rfl

theorem root_marked_focus_sigma_forward (data : Sigma (fun root : V => UpRootFocusAssembly V root)) :
    rootMarkedFocusToSigma (rootMarkedFocusFromSigma data) = data := by
  rcases data with ⟨root, assembly⟩
  rfl

theorem root_marked_focus_root_factor (vertices : FiniteListing V) (root : V) :
    finiteCardinality ⟨rootMarkedFocusAssemblyListing vertices⟩ =
      vertices.elements.length * finiteCardinality ⟨upRootFocusListing vertices root⟩ := by
  rw [cardinality_bijection _ ⟨sigmaListing vertices (upRootFocusListing vertices)⟩
    rootMarkedFocusToSigma rootMarkedFocusFromSigma root_marked_focus_sigma_back root_marked_focus_sigma_forward]
  have rows := cardinality_sigma vertices (fun r => ⟨upRootFocusListing vertices r⟩)
    ⟨sigmaListing vertices (upRootFocusListing vertices)⟩
  have same : (vertices.elements.map (fun r => finiteCardinality ⟨upRootFocusListing vertices r⟩)).sum =
      (vertices.elements.map (fun _ => finiteCardinality ⟨upRootFocusListing vertices root⟩)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    exact up_root_assembly_count_equal_size vertices vertices rfl r root
  exact rows.trans (same.trans (sum_map_constant vertices.elements _))

/-- Focus assemblies with one distinguished UP root on top of n other
labels. This is the actual root-interface content, not a formal solution. -/
noncomputable def focusUpRootKernel (n : Nat) : Int :=
  (finiteCardinality ⟨upRootFocusListing (sumListing unitListing (finListing n)) (Sum.inl ())⟩ : Int)

theorem root_marked_focus_shift_kernel : rootMarkedFocusSeries = seriesShift focusUpRootKernel := by
  funext n
  cases n with
  | zero =>
    have count := root_marked_focus_binomial_convolution (finListing 0)
    rw [fin_listing_length] at count
    have zero : finiteCardinality ⟨rootMarkedFocusAssemblyListing (finListing 0)⟩ = 0 := by
      simpa only [finListing, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, FocusTreeNumber, Nat.mul_zero, Nat.zero_mul, Nat.zero_add,
        Nat.add_zero] using count
    change (finiteCardinality ⟨rootMarkedFocusAssemblyListing (finListing 0)⟩ : Int) = 0
    rw [zero]
    rfl
  | succ n =>
    let root : Fin (n + 1) := ⟨0, by omega⟩
    have count := root_marked_focus_root_factor (finListing (n + 1)) root
    rw [fin_listing_length] at count
    have size : (finListing (n + 1)).elements.length =
        (sumListing unitListing (finListing n)).elements.length := by
      simp only [sumListing, unitListing, List.length_append, List.length_map, List.length_cons,
        List.length_nil, fin_listing_length]
      omega
    have moved := up_root_assembly_count_equal_size (finListing (n + 1))
      (sumListing unitListing (finListing n)) size root (Sum.inl ())
    rw [moved] at count
    exact (congrArg Int.ofNat count).trans (Int.natCast_mul _ _)

/-- Root deletion gives the exact B(T) exp(T) interface: the component
containing the distinguished UP root and the residual components both
retain all direct choices. -/
theorem focus_up_root_kernel_series :
    focusUpRootKernel = exponentialSeriesProduct focusChildSeries (exponentialSeriesExp focusTreeSeries) := by
  have productShift := congrArg (fun first : IntegerSeries =>
    exponentialSeriesProduct first (exponentialSeriesExp focusTreeSeries)) focus_tree_series_shift
  rw [exponential_product_shift_left] at productShift
  have shifted := root_marked_focus_shift_kernel.symm.trans
    (root_marked_focus_series_product.trans productShift)
  funext n
  have coefficient := congrArg (fun series : IntegerSeries => series (n + 1)) shifted
  change ((n + 1 : Nat) : Int) * focusUpRootKernel n =
    ((n + 1 : Nat) : Int) * exponentialSeriesProduct focusChildSeries
      (exponentialSeriesExp focusTreeSeries) n at coefficient
  exact Int.eq_of_mul_eq_mul_left (by omega) coefficient

theorem focus_up_root_kernel_substitution :
    exponentialSeriesCompose focusUpRootKernel pointedConeSeries =
      exponentialSeriesProduct
        (fun n => 2 * exponentialSeriesExp actualFlatTau n - exponentialSeriesOne n - actualFlatTau n)
        (exponentialSeriesExp actualFlatTau) := by
  rw [focus_up_root_kernel_series, exponential_compose_product,
    exponential_exp_compose]
  unfold focusChildSeries
  rw [exponential_compose_subtract, exponential_compose_subtract, exponential_compose_scale,
    exponential_exp_compose, exponential_compose_one]
  rfl

end ReducibleFlow.Formal

