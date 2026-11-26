module
public import LayerEnabledRegimeSieve
public import LayerPrefixGraph
public import ColorPopulationVectors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

def layerFreeRegime (code : Bool × Bool) : LayerIncomingRegime :=
  if code.fst then .pinned code.snd else .unconstrained code.snd

def layerFreeRegimeCode : LayerIncomingRegime → Bool × Bool
  | .unconstrained direct => (false, direct)
  | .pinned direct => (true, direct)
  | _ => (false, false)

theorem layer_free_regime_code_inverse (code : Bool × Bool) :
    layerFreeRegimeCode (layerFreeRegime code) = code := by
  rcases code with ⟨pinned, direct⟩
  cases pinned <;> rfl

theorem layer_no_forced_previous (profile : LayerIncomingProfile C F)
    (noForced : ∀ c, ¬ profile.forced c) : ¬ LayerForcedPrevious profile :=
  fun ⟨c, forced, _⟩ => noForced c forced

theorem layer_free_regime_enabled (profile : LayerIncomingProfile C F)
    (later : profile.first = false) (noForced : ∀ c, ¬ profile.forced c) (code : Bool × Bool) :
    LayerIncomingRegimeEnabled profile (layerFreeRegime code) := by
  rcases code with ⟨pinned, direct⟩
  cases pinned with
  | false => exact later
  | true => exact ⟨later, layer_no_forced_previous profile noForced⟩

theorem layer_free_regime_enabled_inverse (profile : LayerIncomingProfile C F)
    (later : profile.first = false) (noForced : ∀ c, ¬ profile.forced c)
    (regime : LayerIncomingRegime) (enabled : LayerIncomingRegimeEnabled profile regime) :
    layerFreeRegime (layerFreeRegimeCode regime) = regime := by
  cases regime with
  | first =>
    change profile.first = true at enabled
    rw [later] at enabled
    cases enabled
  | unconstrained direct => rfl
  | pinned direct => rfl
  | singleton => exact False.elim (layer_no_forced_previous profile noForced enabled.2.1)

/-- After the first layer, a free target has exactly the four U0/U1/P0/P1
regimes. The first and singleton regimes are excluded by proved profile
conditions, not silently omitted from the finite enumeration. -/
def layerFreeRegimeAssignmentLabels (profiles : V → LayerIncomingProfile C F)
    (later : ∀ v, (profiles v).first = false) (noForced : ∀ v c, ¬ (profiles v).forced c) :
    LabelIso (V → Bool × Bool)
      {regimes : V → LayerIncomingRegime // LayerRegimeAssignmentEnabled profiles regimes} where
  forward := fun codes => ⟨fun v => layerFreeRegime (codes v),
    fun v => layer_free_regime_enabled (profiles v) (later v) (noForced v) (codes v)⟩
  backward := fun regimes v => layerFreeRegimeCode (regimes.val v)
  left_inverse := fun codes => funext (fun v => layer_free_regime_code_inverse (codes v))
  right_inverse := fun regimes => Subtype.ext (funext (fun v =>
    layer_free_regime_enabled_inverse (profiles v) (later v) (noForced v) (regimes.val v) (regimes.property v)))

/-- Literal enabled free-regime assignments aggregate by the four color
populations with their exact multinomial multiplicities. -/
theorem layer_fresh_regime_population_sum (vertices : FiniteListing V)
    (profiles : V → LayerIncomingProfile C F)
    (later : ∀ v, (profiles v).first = false) (noForced : ∀ v c, ¬ (profiles v).forced c)
    (value : ColorPopulationVector vertices (Bool × Bool) → Int) :
    ((layerEnabledRegimeAssignmentListing vertices profiles).elements.map (fun regimes =>
      value (colorPopulationVector vertices (fun v => layerFreeRegimeCode (regimes.val v))))).sum =
        ((colorPopulationVectorListing vertices (productListing boolListing boolListing)).elements.map (fun counts =>
          (colorPopulationVectorCoefficient vertices (productListing boolListing boolListing) counts : Int) *
            value counts)).sum := by
  let labels := layerFreeRegimeAssignmentLabels profiles later noForced
  have encoded := weighted_sum_relabel_integer
    (generalPiListing vertices (fun _ => productListing boolListing boolListing))
    (layerEnabledRegimeAssignmentListing vertices profiles) labels
    (fun codes => value (colorPopulationVector vertices codes))
    (fun regimes => value (colorPopulationVector vertices (fun v => layerFreeRegimeCode (regimes.val v))))
    (fun codes => by
      have roundtrip : (fun v => layerFreeRegimeCode (layerFreeRegime (codes v))) = codes :=
        funext (fun v => layer_free_regime_code_inverse (codes v))
      change value (colorPopulationVector vertices codes) =
        value (colorPopulationVector vertices (fun v => layerFreeRegimeCode (layerFreeRegime (codes v))))
      rw [roundtrip])
  exact encoded.symm.trans (color_population_vector_weighted_grouping vertices
    (productListing boolListing boolListing) value)

/-- Fresh free labels are chosen from the actual currently-unplaced
ordinary frees. The virtual return is excluded and has its separate bit. -/
noncomputable def layerUnplacedFreeListing (frees : FiniteListing F) (plan : LayerPrefixPlan C F) :
    FiniteListing {f : F // plan.position (.inr f) = 0 ∧ plan.ret ≠ some f} :=
  subtypeListing frees (fun f => plan.position (.inr f) = 0 ∧ plan.ret ≠ some f)

theorem layer_fresh_free_label_count (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (k : Nat) :
    finiteCardinality ⟨subsetSizeListing (layerUnplacedFreeListing frees plan) k⟩ =
      Binomial (selectionSize frees.elements (fun f => plan.position (.inr f) = 0 ∧ plan.ret ≠ some f)) k := by
  rw [finite_subset_size_count]
  change Binomial (subtypeListing frees (fun f => plan.position (.inr f) = 0 ∧ plan.ret ≠ some f)).elements.length k = _
  rw [selection_size_listing]

end ReducibleFlow.Formal

