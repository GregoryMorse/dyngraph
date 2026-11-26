module
public import LayerPrefixReachability
public import ConeCoverageRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

def fullLayerPrefixNodeLabels (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v) :
    LabelIso (LayerPlacedNode plan) (Sum C F) where
  forward := Subtype.val
  backward := fun v => ⟨v, placed v⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => rfl

def fullLayerPrefixFedLabels (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v) :
    LabelIso (Option (LayerPlacedNode plan)) (Option (Sum C F)) where
  forward := Option.map (fullLayerPrefixNodeLabels plan placed).forward
  backward := Option.map (fullLayerPrefixNodeLabels plan placed).backward
  left_inverse := label_iso_option_roundtrip (fullLayerPrefixNodeLabels plan placed)
  right_inverse := label_iso_option_roundtrip (fullLayerPrefixNodeLabels plan placed).symm

theorem full_layer_prefix_fed_label (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v)
    (source : Option (LayerPlacedNode plan)) :
    (fullLayerPrefixFedLabels plan placed).forward source = layerPrefixSourceLabel plan source := by
  cases source <;> rfl

theorem full_layer_prefix_cone_kind (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v)
    (source : Option (LayerPlacedNode plan)) :
    LevelConeNode ((fullLayerPrefixFedLabels plan placed).forward source) ↔ LayerPrefixConeNode plan source := by
  cases source with
  | none => rfl
  | some source =>
    rcases source with ⟨node, active⟩
    cases node <;> rfl

def fullLayerPrefixGraphIso (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v)
    (E : Option (Sum C F) → Option (Sum C F) → Prop) :
    GraphIso (fun a b => E (layerPrefixSourceLabel plan a) (layerPrefixSourceLabel plan b)) E where
  forward := (fullLayerPrefixFedLabels plan placed).forward
  backward := (fullLayerPrefixFedLabels plan placed).backward
  left_inverse := (fullLayerPrefixFedLabels plan placed).left_inverse
  right_inverse := (fullLayerPrefixFedLabels plan placed).right_inverse
  edge_iff := fun a b => by rw [full_layer_prefix_fed_label, full_layer_prefix_fed_label]

theorem full_layer_prefix_cone_coverage (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v)
    (E : Option (Sum C F) → Option (Sum C F) → Prop) :
    ConeAvoidCoverage (fun a b => E (layerPrefixSourceLabel plan a) (layerPrefixSourceLabel plan b))
      none (LayerPrefixConeNode plan) ↔ ConeAvoidCoverage E none LevelConeNode :=
  iso_cone_avoid_coverage_iff (fullLayerPrefixGraphIso plan placed E) none
    (LayerPrefixConeNode plan) LevelConeNode (full_layer_prefix_cone_kind plan placed)

end ReducibleFlow.Formal

