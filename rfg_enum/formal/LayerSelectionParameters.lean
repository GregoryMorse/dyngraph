module
public import LayerGlobalPopulationSuccessor
public import FiniteSubsetRealizations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

abbrev LayerRawSelectionParameter (C : Type u) := ((C → Prop) × Bool) × Nat

/-- Explicit feasibility conditions for the ready-cone subset, optional
virtual-return bit and bounded ordinary-fresh count. -/
structure LayerSelectionParameterSpec (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (key : LayerRawSelectionParameter C) : Prop where
  conesUnplaced : ∀ c, key.fst.fst c → plan.position (.inl c) = 0
  conesReady : ∀ a c, plan.focus a = some c → key.fst.fst c → 0 < plan.position (.inl a)
  returnUnplaced : key.fst.snd = true → ∃ f, plan.ret = some f ∧ plan.position (.inr f) = 0
  freshBound : key.snd ≤ selectionSize frees.elements (LayerFreshAllowed plan)
  nonempty : (∃ c, key.fst.fst c) ∨ key.fst.snd = true ∨ 0 < key.snd

theorem layer_selection_key_parameter_spec (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) :
    LayerSelectionParameterSpec frees plan (layerFreshSelectionKey frees plan selected) where
  conesUnplaced := fun c chosen => selected.property.1 (.inl c) chosen
  conesReady := selected.property.2.1
  returnUnplaced := by
    intro chosen
    have witness : ∃ f, plan.ret = some f ∧ selected.val (.inr f) :=
      of_decide_eq_true chosen
    obtain ⟨f, named, hit⟩ := witness
    exact ⟨f, named, selected.property.1 (.inr f) hit⟩
  freshBound := by
    have bound := selection_size_bound (layerUnplacedFreeListing frees plan).elements
      (fun f => selected.val (.inr f.val))
    have length : (layerUnplacedFreeListing frees plan).elements.length =
        selectionSize frees.elements (LayerFreshAllowed plan) :=
      selection_size_listing frees (LayerFreshAllowed plan)
    rw [length] at bound
    exact bound
  nonempty := by
    obtain ⟨node, chosen⟩ := selected.property.2.2
    cases node with
    | inl c => exact Or.inl ⟨c, chosen⟩
    | inr f =>
      by_cases named : plan.ret = some f
      · exact Or.inr (Or.inl (decide_eq_true ⟨f, named, chosen⟩))
      · apply Or.inr
        apply Or.inr
        exact (selection_size_positive_iff_exists (layerUnplacedFreeListing frees plan)
          (fun f => selected.val (.inr f.val))).mpr
          ⟨⟨f, selected.property.1 (.inr f) chosen, named⟩, chosen⟩

def layerParameterPredicate (plan : LayerPrefixPlan C F) (key : LayerRawSelectionParameter C)
    (fresh : LayerFreshVertex plan → Prop) : Sum C F → Prop
  | .inl c => key.fst.fst c
  | .inr f => (plan.ret = some f ∧ key.fst.snd = true) ∨ subsetExtension (LayerFreshAllowed plan) fresh f

theorem layer_parameter_fresh_mark (plan : LayerPrefixPlan C F) (key : LayerRawSelectionParameter C)
    (fresh : LayerFreshVertex plan → Prop) (f : LayerFreshVertex plan) :
    layerParameterPredicate plan key fresh (.inr f.val) ↔ fresh f := by
  constructor
  · rintro (⟨named, _⟩ | ⟨_, chosen⟩)
    · exact False.elim (f.property.2 named)
    · exact chosen
  · intro chosen
    exact Or.inr ⟨f.property, chosen⟩

theorem layer_parameter_fresh_count (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (key : LayerRawSelectionParameter C) (fresh : LayerFreshVertex plan → Prop) :
    layerFreshSelectedCount frees plan (layerParameterPredicate plan key fresh) =
      selectionSize (layerUnplacedFreeListing frees plan).elements fresh := by
  have masks : (fun f : LayerFreshVertex plan => layerParameterPredicate plan key fresh (.inr f.val)) = fresh :=
    funext (fun f => propext (layer_parameter_fresh_mark plan key fresh f))
  unfold layerFreshSelectedCount
  rw [masks]

theorem layer_parameter_return_bit (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (key : LayerRawSelectionParameter C) (valid : LayerSelectionParameterSpec frees plan key)
    (fresh : LayerFreshVertex plan → Prop) :
    layerSelectionReturnBit plan (layerParameterPredicate plan key fresh) = key.fst.snd := by
  apply Bool.eq_iff_iff.mpr
  change decide (∃ f, plan.ret = some f ∧ layerParameterPredicate plan key fresh (.inr f)) = true ↔ key.fst.snd = true
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨f, named, chosen⟩
    rcases chosen with ⟨_, bit⟩ | ⟨allowed, _⟩
    · exact bit
    · exact False.elim (allowed.2 named)
  · intro bit
    obtain ⟨f, named, _⟩ := valid.returnUnplaced bit
    exact ⟨f, named, Or.inl ⟨named, bit⟩⟩

theorem layer_parameter_selection_spec (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (key : LayerRawSelectionParameter C) (valid : LayerSelectionParameterSpec frees plan key)
    (fresh : {chosen : LayerFreshVertex plan → Prop //
      selectionSize (layerUnplacedFreeListing frees plan).elements chosen = key.snd}) :
    LayerNextSelectionSpec plan (layerParameterPredicate plan key fresh.val) := by
  refine ⟨?_, valid.conesReady, ?_⟩
  · intro node chosen
    cases node with
    | inl c => exact valid.conesUnplaced c chosen
    | inr f =>
      rcases chosen with ⟨named, bit⟩ | ⟨allowed, _⟩
      · obtain ⟨r, returnNode, zero⟩ := valid.returnUnplaced bit
        have same : r = f := Option.some.inj (returnNode.symm.trans named)
        exact same ▸ zero
      · exact allowed.1
  · rcases valid.nonempty with cones | returns | freshPositive
    · obtain ⟨c, chosen⟩ := cones
      exact ⟨.inl c, chosen⟩
    · obtain ⟨f, named, _⟩ := valid.returnUnplaced returns
      exact ⟨.inr f, Or.inl ⟨named, returns⟩⟩
    · have positive : 0 < selectionSize (layerUnplacedFreeListing frees plan).elements fresh.val := by
        rw [fresh.property]
        exact freshPositive
      obtain ⟨f, chosen⟩ := (selection_size_positive_iff_exists (layerUnplacedFreeListing frees plan) fresh.val).mp positive
      exact ⟨.inr f.val, (layer_parameter_fresh_mark plan key fresh.val f).mpr chosen⟩

noncomputable def layerParameterFreshSubset (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (key : LayerRawSelectionParameter C) (valid : LayerSelectionParameterSpec frees plan key) :
    {chosen : LayerFreshVertex plan → Prop // selectionSize (layerUnplacedFreeListing frees plan).elements chosen = key.snd} := by
  have bound : key.snd ≤ (layerUnplacedFreeListing frees plan).elements.length := by
    rw [show (layerUnplacedFreeListing frees plan).elements.length =
      selectionSize frees.elements (LayerFreshAllowed plan) from selection_size_listing frees (LayerFreshAllowed plan)]
    exact valid.freshBound
  exact finiteSubsetSizeRealization (layerUnplacedFreeListing frees plan) key.snd bound

noncomputable def layerParameterSelection (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (key : LayerRawSelectionParameter C) (valid : LayerSelectionParameterSpec frees plan key) : LayerNextSelection plan :=
  ⟨layerParameterPredicate plan key (layerParameterFreshSubset frees plan key valid).val,
    layer_parameter_selection_spec frees plan key valid (layerParameterFreshSubset frees plan key valid)⟩

theorem layer_parameter_selection_key (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (key : LayerRawSelectionParameter C) (valid : LayerSelectionParameterSpec frees plan key) :
    layerFreshSelectionKey frees plan (layerParameterSelection frees plan key valid) = key := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact layer_parameter_return_bit frees plan key valid (layerParameterFreshSubset frees plan key valid).val
  · exact (layer_parameter_fresh_count frees plan key (layerParameterFreshSubset frees plan key valid).val).trans
      (layerParameterFreshSubset frees plan key valid).property

/-- Exact feasible-key characterization. The displayed parameter guards
are sufficient as well as necessary and require no literal fresh-label
search to decide whether a next layer exists. -/
theorem layer_selection_parameter_realized_iff (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (key : LayerRawSelectionParameter C) :
    (∃ selected : LayerNextSelection plan, layerFreshSelectionKey frees plan selected = key) ↔
      LayerSelectionParameterSpec frees plan key := by
  constructor
  · rintro ⟨selected, named⟩
    rw [← named]
    exact layer_selection_key_parameter_spec frees plan selected
  · intro valid
    exact ⟨layerParameterSelection frees plan key valid, layer_parameter_selection_key frees plan key valid⟩

end ReducibleFlow.Formal


