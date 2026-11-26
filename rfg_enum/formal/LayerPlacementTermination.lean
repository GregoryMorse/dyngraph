module
public import CoverDegreeCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def layerPlacementNextPosition (position : V → Nat) (height : Nat)
    (selected : V → Prop) (v : V) : Nat :=
  if selected v then height + 1 else position v

noncomputable def layerPlacementRemaining (vertices : FiniteListing V) (position : V → Nat) : Nat :=
  selectionSize vertices.elements (fun v => position v = 0)

theorem layer_placement_next_unplaced (position : V → Nat) (height : Nat)
    (selected : V → Prop) (v : V) :
    layerPlacementNextPosition position height selected v = 0 ↔ position v = 0 ∧ ¬ selected v := by
  by_cases chosen : selected v <;> simp [layerPlacementNextPosition, chosen]

theorem layer_placement_keeps_placed (position : V → Nat) (height : Nat)
    (selected : V → Prop) (unplaced : ∀ v, selected v → position v = 0)
    (v : V) (placed : 0 < position v) :
    layerPlacementNextPosition position height selected v = position v := by
  have notChosen : ¬ selected v := fun chosen => by
    have zero := unplaced v chosen
    omega
  simp [layerPlacementNextPosition, notChosen]

theorem layer_placement_selected_rank (position : V → Nat) (height : Nat)
    (selected : V → Prop) (v : V) (chosen : selected v) :
    layerPlacementNextPosition position height selected v = height + 1 := by
  simp [layerPlacementNextPosition, chosen]

/-- Exact depletion of the actual unplaced vertex family by the literal
new-layer selection; the return, when selected, is an ordinary vertex
for this termination measure. -/
theorem layer_placement_remaining_balance (vertices : FiniteListing V) (position : V → Nat)
    (height : Nat) (selected : V → Prop) (unplaced : ∀ v, selected v → position v = 0) :
    layerPlacementRemaining vertices position = selectionSize vertices.elements selected +
      layerPlacementRemaining vertices (layerPlacementNextPosition position height selected) := by
  let cover : CoverPredicate selected := ⟨fun v => position v = 0, unplaced⟩
  have split := cover_selected_size vertices selected cover
  have contained : ∀ v, position v = 0 ∧ ¬ selected v → ¬ selected v := fun _ hit => hit.2
  have restricted := contained_selection_size vertices contained
  have flags : subsetRestriction (fun v => ¬ selected v) (fun v => position v = 0 ∧ ¬ selected v) =
      coverComplement selected cover := by
    funext v
    apply propext
    exact ⟨fun hit => hit.1, fun hit => ⟨hit, v.property⟩⟩
  rw [flags] at restricted
  have next : (fun v => layerPlacementNextPosition position height selected v = 0) =
      (fun v => position v = 0 ∧ ¬ selected v) :=
    funext (fun v => propext (layer_placement_next_unplaced position height selected v))
  change selectionSize vertices.elements (fun v => position v = 0) =
    selectionSize vertices.elements selected +
      selectionSize vertices.elements (fun v => layerPlacementNextPosition position height selected v = 0)
  rw [next, ← restricted]
  exact split

theorem layer_placement_nonempty_decreases (vertices : FiniteListing V) (position : V → Nat)
    (height : Nat) (selected : V → Prop) (unplaced : ∀ v, selected v → position v = 0)
    (nonempty : ∃ v, selected v) :
    layerPlacementRemaining vertices (layerPlacementNextPosition position height selected) <
      layerPlacementRemaining vertices position := by
  obtain ⟨v, chosen⟩ := nonempty
  have positive := finite_listing_positive (subtypeListing vertices selected) ⟨v, chosen⟩
  rw [selection_size_listing] at positive
  have balance := layer_placement_remaining_balance vertices position height selected unplaced
  omega

def LayerPlacementSuccessor (position nextPosition : V → Nat) : Prop :=
  ∃ height selected, (∀ v, selected v → position v = 0) ∧ (∃ v, selected v) ∧
    nextPosition = layerPlacementNextPosition position height selected

theorem layer_placement_successor_decreases (vertices : FiniteListing V)
    (position nextPosition : V → Nat) (step : LayerPlacementSuccessor position nextPosition) :
    layerPlacementRemaining vertices nextPosition < layerPlacementRemaining vertices position := by
  obtain ⟨height, selected, unplaced, nonempty, rfl⟩ := step
  exact layer_placement_nonempty_decreases vertices position height selected unplaced nonempty

theorem layer_placement_accessible (vertices : FiniteListing V) (position : V → Nat) :
    Acc (fun next current => LayerPlacementSuccessor current next) position := by
  have all : ∀ n current, layerPlacementRemaining vertices current = n →
      Acc (fun next previous => LayerPlacementSuccessor previous next) current := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current size
      apply Acc.intro
      intro next step
      have decreases := layer_placement_successor_decreases vertices current next step
      have smaller : layerPlacementRemaining vertices next < n := by omega
      exact ih (layerPlacementRemaining vertices next) smaller next rfl
  exact all (layerPlacementRemaining vertices position) position rfl

theorem layer_placement_well_founded (vertices : FiniteListing V) :
    WellFounded (fun (next current : V → Nat) => LayerPlacementSuccessor current next) :=
  ⟨layer_placement_accessible vertices⟩

end ReducibleFlow.Formal

