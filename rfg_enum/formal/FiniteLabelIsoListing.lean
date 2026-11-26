module
public import FiniteGroupBurnside
public import FinitePiBoundary
public import PointedRegionTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev InverseFunctionPair (V : Type u) :=
  {pair : (V → V) × (V → V) //
    (∀ v, pair.snd (pair.fst v) = v) ∧ (∀ v, pair.fst (pair.snd v) = v)}

def labelIsoFunctionPairLabels (V : Type u) : LabelIso (LabelIso V V) (InverseFunctionPair V) where
  forward labels := ⟨(labels.forward, labels.backward), labels.left_inverse, labels.right_inverse⟩
  backward pair := ⟨pair.val.fst, pair.val.snd, pair.property.1, pair.property.2⟩
  left_inverse := by intro labels; cases labels; rfl
  right_inverse := by rintro ⟨⟨forward, backward⟩, valid⟩; rfl

noncomputable def labelIsoListing (vertices : FiniteListing V) : FiniteListing (LabelIso V V) := by
  let functions := generalPiListing vertices (fun _ => vertices)
  let pairs : FiniteListing (InverseFunctionPair V) := subtypeListing (productListing functions functions)
    (fun pair => (∀ v, pair.snd (pair.fst v) = v) ∧ (∀ v, pair.fst (pair.snd v) = v))
  exact listingFromCover (pairs.elements.map (labelIsoFunctionPairLabels V).backward) (by
    intro labels
    exact List.mem_map.mpr ⟨(labelIsoFunctionPairLabels V).forward labels,
      pairs.complete _, (labelIsoFunctionPairLabels V).left_inverse labels⟩)

abbrev RootFixingLabelIso (root : V) := {labels : LabelIso V V // labels.forward root = root}

noncomputable def rootFixingLabelIsoListing (vertices : FiniteListing V) (root : V) :
    FiniteListing (RootFixingLabelIso root) :=
  subtypeListing (labelIsoListing vertices) (fun labels => labels.forward root = root)

end ReducibleFlow.Formal


