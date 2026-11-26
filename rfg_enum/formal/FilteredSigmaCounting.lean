module
public import WeightedRelabeling
public import ConeLabelCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : A → Type w}

open Classical

theorem cardinality_filtered_sigma (indices : FiniteListing A) (fibers : ∀ a, FiniteListing (B a))
    (selected : A → Prop) :
    finiteCardinality ⟨subtypeListing (sigmaListing indices fibers) (fun data => selected data.fst)⟩ =
      (indices.elements.map (fun a => if selected a then finiteCardinality ⟨fibers a⟩ else 0)).sum := by
  classical
  let listing := subtypeListing (sigmaListing indices fibers) (fun data => selected data.fst)
  have ones : finiteCardinality ⟨listing⟩ = (listing.elements.map (fun _ => 1)).sum := by
    rw [cardinality_from_listing, sum_map_constant, Nat.mul_one]
  have filtered := weighted_subtype_sum (sigmaListing indices fibers) (fun data => selected data.fst) (fun _ => 1)
  have grouped := weighted_sigma_sum indices fibers (fun data => if selected data.fst then 1 else 0)
  refine ones.trans (filtered.trans (grouped.trans ?_))
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases member : selected a
  · simp only [if_pos member, sum_map_constant, Nat.mul_one]
    exact (cardinality_from_listing ⟨fibers a⟩ (fibers a)).symm
  · simp only [if_neg member, sum_map_constant, Nat.mul_zero]

end ReducibleFlow.Formal

