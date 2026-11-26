module
public import RetainedForestSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w z
variable {I : Type u} {J : Type v} {L : I → Type w} {R : J → Type z}

def productSigmaPairLabels : LabelIso ((Sigma L) × (Sigma R))
    (Sigma (fun pair : I × J => L pair.fst × R pair.snd)) where
  forward := fun data => ⟨(data.fst.fst, data.snd.fst), data.fst.snd, data.snd.snd⟩
  backward := fun data => (⟨data.fst.fst, data.snd.fst⟩, ⟨data.fst.snd, data.snd.snd⟩)
  left_inverse := fun data => by rcases data with ⟨⟨i, l⟩, ⟨j, r⟩⟩; rfl
  right_inverse := fun data => by rcases data with ⟨⟨i, j⟩, ⟨l, r⟩⟩; rfl

theorem weighted_product_sigma_pair_integer_sum (first : FiniteListing I) (second : FiniteListing J)
    (left : ∀ i, FiniteListing (L i)) (right : ∀ j, FiniteListing (R j))
    (weight : (Sigma L) × (Sigma R) → Int) :
    ((productListing (sigmaListing first left) (sigmaListing second right)).elements.map weight).sum =
      ((productListing first second).elements.map (fun pair =>
        ((productListing (left pair.fst) (right pair.snd)).elements.map (fun choices =>
          weight (⟨pair.fst, choices.fst⟩, ⟨pair.snd, choices.snd⟩))).sum)).sum := by
  let target := sigmaListing (productListing first second)
    (fun pair => productListing (left pair.fst) (right pair.snd))
  have moved := weighted_sum_relabel_integer
    (productListing (sigmaListing first left) (sigmaListing second right)) target productSigmaPairLabels weight
    (fun data => weight (productSigmaPairLabels.backward data)) (fun _ => rfl)
  exact moved.trans (weighted_sigma_sum_integer _ _ _)

end ReducibleFlow.Formal

