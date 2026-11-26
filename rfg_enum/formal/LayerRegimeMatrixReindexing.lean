module
public import LayerOptionalEdgeBijection
public import LayerEnabledRegimeSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

open Classical

def layerRegimeDirectBit : LayerIncomingRegime → Bool
  | .first => true
  | .unconstrained direct => direct
  | .pinned direct => direct
  | .singleton => false

def LayerRegimeFreeAllowed (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) (f : F) (v : V) : Prop :=
  (profiles v).eligibleFrees f ∧ match regimes v with
  | .first => False
  | .unconstrained _ => True
  | .pinned _ => ¬ (profiles v).previousFrees f
  | .singleton => False

abbrev LayerRegimeFreeMatrix (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) :=
  {edges : F → V → Prop // ∀ f v, edges f v → LayerRegimeFreeAllowed profiles regimes f v}

noncomputable def layerRegimeFreeMatrixListing (frees : FiniteListing F) (vertices : FiniteListing V)
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime) :
    FiniteListing (LayerRegimeFreeMatrix profiles regimes) :=
  subtypeListing (matrixListing frees vertices) _

def regimeConfigurationToFreeMatrix (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime)
    (config : {config : LayerIncomingConfiguration profiles //
      LayerRegimeConfigurationCompatible profiles regimes config}) : LayerRegimeFreeMatrix profiles regimes := by
  refine ⟨fun f v => (config.val v).val.freeSources f, ?_⟩
  intro f v edge
  refine ⟨(config.val v).property f edge, ?_⟩
  have matched := (config.property v).2
  cases shape : regimes v with
  | first =>
    rw [shape] at matched
    exact matched.2.2 f edge
  | unconstrained direct => exact True.intro
  | pinned direct =>
    rw [shape] at matched
    change (config.val v).val.direct = direct ∧
      (∀ f, (profiles v).previousFrees f → ¬ (config.val v).val.freeSources f) at matched
    exact fun previous => matched.2 f previous edge
  | singleton =>
    rw [shape] at matched
    change (config.val v).val.direct = false ∧ ∀ f, ¬ (config.val v).val.freeSources f at matched
    exact matched.2 f edge

def freeMatrixToRegimeConfiguration (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled profiles regimes)
    (firstEmpty : ∀ v, regimes v = .first → ∀ c, ¬ (profiles v).forced c)
    (matrix : LayerRegimeFreeMatrix profiles regimes) :
    {config : LayerIncomingConfiguration profiles // LayerRegimeConfigurationCompatible profiles regimes config} := by
  let config : LayerIncomingConfiguration profiles := fun v =>
    ⟨⟨layerRegimeDirectBit (regimes v), fun f => matrix.val f v⟩,
      fun f edge => (matrix.property f v edge).1⟩
  refine ⟨config, ?_⟩
  intro v
  refine ⟨enabled v, ?_⟩
  cases shape : regimes v with
  | first =>
    refine ⟨?_, firstEmpty v shape, ?_⟩
    · simp [config, shape, layerRegimeDirectBit]
    intro f edge
    have allowed := (matrix.property f v edge).2
    simpa only [shape] using allowed
  | unconstrained direct => simp [config, LayerIncomingRegimeMatches, shape, layerRegimeDirectBit]
  | pinned direct =>
    refine ⟨?_, ?_⟩
    · simp [config, shape, layerRegimeDirectBit]
    intro f previous edge
    have allowed := (matrix.property f v edge).2
    rw [shape] at allowed
    change ¬ (profiles v).previousFrees f at allowed
    exact allowed previous
  | singleton =>
    refine ⟨?_, ?_⟩
    · simp [config, shape, layerRegimeDirectBit]
    intro f edge
    have allowed := (matrix.property f v edge).2
    simpa only [shape] using allowed

theorem layer_incoming_bits_ext {first second : LayerIncomingBits F}
    (direct : first.direct = second.direct) (sources : first.freeSources = second.freeSources) :
    first = second := by
  cases first
  cases second
  cases direct
  cases sources
  rfl

theorem regime_configuration_direct_bit (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime)
    (config : {config : LayerIncomingConfiguration profiles //
      LayerRegimeConfigurationCompatible profiles regimes config}) (v : V) :
    layerRegimeDirectBit (regimes v) = (config.val v).val.direct := by
  have matched := (config.property v).2
  cases shape : regimes v with
  | first =>
    rw [shape] at matched
    change (config.val v).val.direct = true ∧ _ at matched
    exact matched.1.symm
  | unconstrained direct =>
    rw [shape] at matched
    change (config.val v).val.direct = direct at matched
    exact matched.symm
  | pinned direct =>
    rw [shape] at matched
    change (config.val v).val.direct = direct ∧ _ at matched
    exact matched.1.symm
  | singleton =>
    rw [shape] at matched
    change (config.val v).val.direct = false ∧ _ at matched
    exact matched.1.symm

theorem regime_configuration_matrix_inverse (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled profiles regimes)
    (firstEmpty : ∀ v, regimes v = .first → ∀ c, ¬ (profiles v).forced c)
    (config : {config : LayerIncomingConfiguration profiles //
      LayerRegimeConfigurationCompatible profiles regimes config}) :
    freeMatrixToRegimeConfiguration profiles regimes enabled firstEmpty
      (regimeConfigurationToFreeMatrix profiles regimes config) = config := by
  apply Subtype.ext
  funext v
  apply Subtype.ext
  apply layer_incoming_bits_ext
  · exact regime_configuration_direct_bit profiles regimes config v
  · rfl

theorem regime_matrix_configuration_inverse (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled profiles regimes)
    (firstEmpty : ∀ v, regimes v = .first → ∀ c, ¬ (profiles v).forced c)
    (matrix : LayerRegimeFreeMatrix profiles regimes) :
    regimeConfigurationToFreeMatrix profiles regimes
      (freeMatrixToRegimeConfiguration profiles regimes enabled firstEmpty matrix) = matrix :=
  Subtype.ext rfl

def layerRegimeConfigurationMatrixLabels (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled profiles regimes)
    (firstEmpty : ∀ v, regimes v = .first → ∀ c, ¬ (profiles v).forced c) :
    LabelIso {config : LayerIncomingConfiguration profiles //
      LayerRegimeConfigurationCompatible profiles regimes config}
      (LayerRegimeFreeMatrix profiles regimes) where
  forward := regimeConfigurationToFreeMatrix profiles regimes
  backward := freeMatrixToRegimeConfiguration profiles regimes enabled firstEmpty
  left_inverse := regime_configuration_matrix_inverse profiles regimes enabled firstEmpty
  right_inverse := regime_matrix_configuration_inverse profiles regimes enabled firstEmpty

theorem layer_regime_matrix_weighted_sum (frees : FiniteListing F) (vertices : FiniteListing V)
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled profiles regimes)
    (firstEmpty : ∀ v, regimes v = .first → ∀ c, ¬ (profiles v).forced c)
    (weight : LayerRegimeFreeMatrix profiles regimes → Int) :
    ((layerRegimeConfigurationListing vertices frees profiles regimes).elements.map (fun config =>
      weight (regimeConfigurationToFreeMatrix profiles regimes config))).sum =
        ((layerRegimeFreeMatrixListing frees vertices profiles regimes).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (layerRegimeConfigurationMatrixLabels profiles regimes enabled firstEmpty)
    _ weight (fun _ => rfl)

end ReducibleFlow.Formal

