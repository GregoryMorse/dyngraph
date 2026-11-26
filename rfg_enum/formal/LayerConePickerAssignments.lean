module
public import LayerConePickerConvolution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {V : Type q} {C : Type u} {F : Type w}

open Classical

abbrev LayerConePickerChoice (kind : LayerConePickerKind) :=
  {regime : LayerIncomingRegime // regime ∈ layerConePickerRegimes kind}

def layerConePickerChoiceListing (kind : LayerConePickerKind) :
    FiniteListing (LayerConePickerChoice kind) where
  elements := (layerConePickerRegimes kind).attach
  nodup := by cases kind <;> decide
  complete := List.mem_attach _

def layerConePickerChoiceDefault (kind : LayerConePickerKind) : LayerConePickerChoice kind :=
  ⟨.unconstrained false, by cases kind <;> simp [layerConePickerRegimes]⟩

theorem layer_cone_picker_choice_observation (kind : LayerConePickerKind)
    (observe : LayerConePickerKey → Int) :
    ((layerConePickerChoiceListing kind).elements.map (fun choice =>
      layerIncomingRegimeSign choice.val * observe (layerConePickerRegimeKey choice.val))).sum =
      weightedTableObservation (layerConePickerCells kind) observe := by
  cases kind <;> rfl

def layerConePickerAssignmentKey (labels : List V) (regimes : V → LayerIncomingRegime) :
    LayerConePickerKey :=
  labels.foldr (fun v tail => layerConePickerKeyAdd tail (layerConePickerRegimeKey (regimes v))) (0, 0, 0)

theorem layer_cone_picker_assignment_key_cons (v : V) (labels : List V)
    (regimes : V → LayerIncomingRegime) :
    layerConePickerAssignmentKey (v :: labels) regimes =
      layerConePickerKeyAdd (layerConePickerAssignmentKey labels regimes)
        (layerConePickerRegimeKey (regimes v)) := rfl

theorem layer_cone_picker_assignment_key_congr (labels : List V)
    (first second : V → LayerIncomingRegime)
    (same : ∀ v, v ∈ labels → first v = second v) :
    layerConePickerAssignmentKey labels first = layerConePickerAssignmentKey labels second := by
  induction labels with
  | nil => rfl
  | cons v labels ih =>
    rw [layer_cone_picker_assignment_key_cons, layer_cone_picker_assignment_key_cons,
      same v (List.mem_cons_self)]
    rw [ih (fun x member => same x (List.mem_cons.mpr (Or.inr member)))]

theorem layer_cone_picker_pi_set_key [DecidableEq V] (kinds : V → LayerConePickerKind)
    (choices : ∀ v, LayerConePickerChoice (kinds v)) (v : V)
    (choice : LayerConePickerChoice (kinds v)) {labels : List V} (fresh : v ∉ labels) :
    layerConePickerAssignmentKey (v :: labels) (fun x => (piSet choices v choice x).val) =
      layerConePickerKeyAdd
        (layerConePickerAssignmentKey labels (fun x => (choices x).val))
        (layerConePickerRegimeKey choice.val) := by
  rw [layer_cone_picker_assignment_key_cons, pi_set_at]
  apply congrArg (fun key => layerConePickerKeyAdd key (layerConePickerRegimeKey choice.val))
  apply layer_cone_picker_assignment_key_congr
  intro x member
  rw [pi_set_other choices v choice x (fun same => fresh (same ▸ member))]

/-- The literal product of independently enabled choices is exactly
the cone-statistic convolution, including every sign and every collision. -/
theorem layer_cone_picker_pi_candidates [DecidableEq V] (kinds : V → LayerConePickerKind)
    (defaults : ∀ v, LayerConePickerChoice (kinds v))
    {labels : List V} (nodup : labels.Nodup) (observe : LayerConePickerKey → Int) :
    ((piCandidates (fun v => (layerConePickerChoiceListing (kinds v)).elements) defaults labels).map
      (fun choices =>
        (labels.map (fun v => layerIncomingRegimeSign (choices v).val)).prod *
        observe (layerConePickerAssignmentKey labels (fun v => (choices v).val)))).sum =
      weightedTableObservation (layerConePickerRawFold (labels.map kinds)) observe := by
  induction labels generalizing observe with
  | nil => simp [piCandidates, layerConePickerAssignmentKey, layerConePickerRawFold, weightedTableObservation]
  | cons v labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    rw [piCandidates, flat_map_weight_sum_integer]
    have rows : ∀ choices : (∀ x, LayerConePickerChoice (kinds x)),
        (((layerConePickerChoiceListing (kinds v)).elements.map (fun choice => piSet choices v choice)).map
          (fun f => ((v :: labels).map (fun x => layerIncomingRegimeSign (f x).val)).prod *
            observe (layerConePickerAssignmentKey (v :: labels) (fun x => (f x).val)))).sum =
        (labels.map (fun x => layerIncomingRegimeSign (choices x).val)).prod *
          weightedTableObservation (layerConePickerCells (kinds v))
            (fun key => observe (layerConePickerKeyAdd
              (layerConePickerAssignmentKey labels (fun x => (choices x).val)) key)) := by
      intro choices
      rw [List.map_map]
      simp only [Function.comp_def]
      have terms : ∀ choice : LayerConePickerChoice (kinds v),
          ((v :: labels).map (fun x => layerIncomingRegimeSign (piSet choices v choice x).val)).prod *
            observe (layerConePickerAssignmentKey (v :: labels) (fun x => (piSet choices v choice x).val)) =
          (labels.map (fun x => layerIncomingRegimeSign (choices x).val)).prod *
            (layerIncomingRegimeSign choice.val *
              observe (layerConePickerKeyAdd
                (layerConePickerAssignmentKey labels (fun x => (choices x).val))
                (layerConePickerRegimeKey choice.val))) := by
        intro choice
        rw [pi_set_weight_product_integer (fun x item => layerIncomingRegimeSign item.val)
          choices v choice fresh, layer_cone_picker_pi_set_key kinds choices v choice fresh]
        rw [Int.mul_comm (layerIncomingRegimeSign choice.val), Int.mul_assoc]
      rw [show (fun choice : LayerConePickerChoice (kinds v) => _) =
        (fun choice => (labels.map (fun x => layerIncomingRegimeSign (choices x).val)).prod *
          (layerIncomingRegimeSign choice.val *
            observe (layerConePickerKeyAdd
              (layerConePickerAssignmentKey labels (fun x => (choices x).val))
              (layerConePickerRegimeKey choice.val)))) from funext terms,
        sum_map_mul_left_integer]
      apply congrArg (fun n => (labels.map (fun x => layerIncomingRegimeSign (choices x).val)).prod * n)
      exact layer_cone_picker_choice_observation (kinds v) (fun key =>
        observe (layerConePickerKeyAdd (layerConePickerAssignmentKey labels (fun x => (choices x).val)) key))
    have outer := congrArg List.sum (List.map_congr_left
      (l := piCandidates (fun x => (layerConePickerChoiceListing (kinds x)).elements) defaults labels)
      (fun choices _ => rows choices))
    refine outer.trans ?_
    rw [List.map_cons, layerConePickerRawFold, layer_cone_picker_raw_convolution_observation]
    exact ih tail (fun key => weightedTableObservation (layerConePickerCells (kinds v))
      (fun other => observe (layerConePickerKeyAdd key other)))

theorem layer_cone_picker_assignment_product (vertices : FiniteListing V)
    (kinds : V → LayerConePickerKind) (observe : LayerConePickerKey → Int) :
    ((piListing vertices (fun v => layerConePickerChoiceListing (kinds v))
      (fun v => layerConePickerChoiceDefault (kinds v))).elements.map (fun choices =>
        (vertices.elements.map (fun v => layerIncomingRegimeSign (choices v).val)).prod *
          observe (layerConePickerAssignmentKey vertices.elements (fun v => (choices v).val)))).sum =
      weightedTableObservation (layerConePickerFold (vertices.elements.map kinds)) observe := by
  classical
  exact (layer_cone_picker_pi_candidates kinds _ vertices.nodup observe).trans
    (layer_cone_picker_fold_observation _ observe).symm

/-- The product is over actual enabled incoming regimes, not an
independent proxy alphabet. The first layer is deliberately excluded. -/
noncomputable def layerConePickerEnabledLabels (profiles : V → LayerIncomingProfile C F)
    (noninitial : ∀ v, (profiles v).first = false) :
    LabelIso
      (∀ v, LayerConePickerChoice (layerConePickerKind (profiles v)))
      {regimes : V → LayerIncomingRegime // LayerRegimeAssignmentEnabled profiles regimes} where
  forward := fun choices => ⟨fun v => (choices v).val, fun v =>
    (layer_cone_picker_enabled_kind (profiles v) (noninitial v) _).mpr (choices v).property⟩
  backward := fun regimes v => ⟨regimes.val v,
    (layer_cone_picker_enabled_kind (profiles v) (noninitial v) _).mp (regimes.property v)⟩
  left_inverse := by intro choices; funext v; apply Subtype.ext; rfl
  right_inverse := by intro regimes; apply Subtype.ext; rfl

theorem layer_cone_picker_enabled_product (vertices : FiniteListing V)
    (profiles : V → LayerIncomingProfile C F) (noninitial : ∀ v, (profiles v).first = false)
    (observe : LayerConePickerKey → Int) :
    ((layerEnabledRegimeAssignmentListing vertices profiles).elements.map (fun regimes =>
      layerRegimeAssignmentSign vertices regimes.val *
        observe (layerConePickerAssignmentKey vertices.elements regimes.val))).sum =
      weightedTableObservation
        (layerConePickerFold (vertices.elements.map (fun v => layerConePickerKind (profiles v)))) observe := by
  have transport := weighted_sum_relabel_integer
    (piListing vertices (fun v => layerConePickerChoiceListing (layerConePickerKind (profiles v)))
      (fun v => layerConePickerChoiceDefault (layerConePickerKind (profiles v))))
    (layerEnabledRegimeAssignmentListing vertices profiles)
    (layerConePickerEnabledLabels profiles noninitial)
    (fun choices => (vertices.elements.map (fun v => layerIncomingRegimeSign (choices v).val)).prod *
      observe (layerConePickerAssignmentKey vertices.elements (fun v => (choices v).val)))
    (fun regimes => layerRegimeAssignmentSign vertices regimes.val *
      observe (layerConePickerAssignmentKey vertices.elements regimes.val))
    (fun _ => rfl)
  exact transport.symm.trans (layer_cone_picker_assignment_product vertices _ observe)


theorem layer_cone_picker_assignment_previous (labels : List V) (regimes : V → LayerIncomingRegime) :
    (layerConePickerAssignmentKey labels regimes).fst =
      (labels.map (fun v => bitValue (decide (layerRegimePreviousOpen (regimes v))))).sum := by
  classical
  induction labels with
  | nil => rfl
  | cons v labels ih =>
    rw [layer_cone_picker_assignment_key_cons]
    change (layerConePickerAssignmentKey labels regimes).fst + (layerConePickerRegimeKey (regimes v)).fst = _
    rw [ih, layer_cone_picker_previous_open]
    simp only [List.map_cons, List.sum_cons, Nat.add_comm]

theorem layer_cone_picker_assignment_older (labels : List V) (regimes : V → LayerIncomingRegime) :
    (layerConePickerAssignmentKey labels regimes).fst +
        (layerConePickerAssignmentKey labels regimes).snd.fst =
      (labels.map (fun v => bitValue (decide (layerRegimeOlderOpen (regimes v))))).sum := by
  classical
  induction labels with
  | nil => rfl
  | cons v labels ih =>
    rw [layer_cone_picker_assignment_key_cons]
    change ((layerConePickerAssignmentKey labels regimes).fst + (layerConePickerRegimeKey (regimes v)).fst) +
        ((layerConePickerAssignmentKey labels regimes).snd.fst + (layerConePickerRegimeKey (regimes v)).snd.fst) = _
    rw [List.map_cons, List.sum_cons]
    have term := layer_cone_picker_older_open (regimes v)
    omega

theorem layer_cone_picker_assignment_direct (labels : List V) (regimes : V → LayerIncomingRegime) :
    (layerConePickerAssignmentKey labels regimes).snd.snd =
      (labels.map (fun v => bitValue (layerRegimeDirectBit (regimes v)))).sum := by
  induction labels with
  | nil => rfl
  | cons v labels ih =>
    rw [layer_cone_picker_assignment_key_cons]
    change (layerConePickerAssignmentKey labels regimes).snd.snd +
      (layerConePickerRegimeKey (regimes v)).snd.snd = _
    rw [ih, layer_cone_picker_direct_bit]
    simp only [List.map_cons, List.sum_cons, Nat.add_comm]

noncomputable def layerSelectedConePickerListing (cones : FiniteListing C)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    FiniteListing {c : C // selected.val (.inl c)} :=
  subtypeListing cones (fun c => selected.val (.inl c))

noncomputable def layerSelectedConePickerProfiles (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (c : {c : C // selected.val (.inl c)}) : LayerIncomingProfile C F :=
  LayerNextProfiles plan selected.val ⟨.inl c.val, c.property⟩

/-- Selected physical cones in an actual noninitial transition are
summed exactly by the convolution. The virtual return is not absorbed. -/
theorem layer_next_selected_cone_picker_product (cones : FiniteListing C)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (observe : LayerConePickerKey → Int) :
    ((layerEnabledRegimeAssignmentListing (layerSelectedConePickerListing cones plan selected)
      (layerSelectedConePickerProfiles plan selected)).elements.map (fun regimes =>
        layerRegimeAssignmentSign (layerSelectedConePickerListing cones plan selected) regimes.val *
          observe (layerConePickerAssignmentKey
            (layerSelectedConePickerListing cones plan selected).elements regimes.val))).sum =
      weightedTableObservation
        (layerConePickerFold ((layerSelectedConePickerListing cones plan selected).elements.map
          (fun c => layerConePickerKind (layerSelectedConePickerProfiles plan selected c)))) observe := by
  apply layer_cone_picker_enabled_product
  intro c
  simp [layerSelectedConePickerProfiles, LayerNextProfiles, layerNextIncomingProfile, later]

end ReducibleFlow.Formal

