module
public import CycleInventoryConjugacy
public import ActualLoopProfileExponents

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def fixedMarkedPredicate (permutation : LabelIso V V) (marked : V → Prop)
    (fixed : ∀ vertex, marked vertex → permutation.forward vertex = vertex) :
    InvariantPredicate permutation :=
  ⟨marked, fun vertex => by
    constructor
    · intro selected
      rw [fixed vertex selected]
      exact selected
    · intro selected
      have nextFixed := fixed (permutation.forward vertex) selected
      have same : permutation.forward vertex = vertex := label_iso_injective permutation nextFixed
      exact same ▸ selected⟩

def markedComplementPermutation (permutation : LabelIso V V) (marked : V → Prop)
    (fixed : ∀ vertex, marked vertex → permutation.forward vertex = vertex) :
    LabelIso {vertex // ¬ marked vertex} {vertex // ¬ marked vertex} :=
  invariantSubsetPermutation permutation
    (complementInvariantPredicate permutation (fixedMarkedPredicate permutation marked fixed))

noncomputable def markedComplementListing (vertices : FiniteListing V) (marked : V → Prop) :
    FiniteListing {vertex // ¬ marked vertex} := subtypeListing vertices (fun vertex => ¬ marked vertex)

noncomputable def markedPermutationInventory (vertices : FiniteListing V) (marked : V → Prop)
    (permutation : LabelIso V V) (fixed : ∀ vertex, marked vertex → permutation.forward vertex = vertex) :
    Nat → Nat :=
  PermutationOrbitInventory (markedComplementListing vertices marked)
    (markedComplementPermutation permutation marked fixed)

noncomputable def extendMarkedComplementLabels (marked : V → Prop)
    (labels : LabelIso {vertex // ¬ marked vertex} {vertex // ¬ marked vertex}) : LabelIso V V := by
  classical
  exact {
    forward := fun vertex => if selected : marked vertex then vertex else (labels.forward ⟨vertex, selected⟩).val
    backward := fun vertex => if selected : marked vertex then vertex else (labels.backward ⟨vertex, selected⟩).val
    left_inverse := by
      intro vertex
      by_cases selected : marked vertex
      · simp only [dif_pos selected]
      · have imageUnmarked := (labels.forward ⟨vertex, selected⟩).property
        simp only [dif_neg selected, dif_neg imageUnmarked]
        exact congrArg Subtype.val (labels.left_inverse ⟨vertex, selected⟩)
    right_inverse := by
      intro vertex
      by_cases selected : marked vertex
      · simp only [dif_pos selected]
      · have imageUnmarked := (labels.backward ⟨vertex, selected⟩).property
        simp only [dif_neg selected, dif_neg imageUnmarked]
        exact congrArg Subtype.val (labels.right_inverse ⟨vertex, selected⟩) }

theorem extended_marked_label_fixed (marked : V → Prop)
    (labels : LabelIso {vertex // ¬ marked vertex} {vertex // ¬ marked vertex})
    (vertex : V) (selected : marked vertex) :
    (extendMarkedComplementLabels marked labels).forward vertex = vertex := by
  classical
  simp only [extendMarkedComplementLabels, dif_pos selected]

theorem extended_marked_label_commutes (marked : V → Prop) (first second : LabelIso V V)
    (firstFixed : ∀ vertex, marked vertex → first.forward vertex = vertex)
    (secondFixed : ∀ vertex, marked vertex → second.forward vertex = vertex)
    (labels : LabelIso {vertex // ¬ marked vertex} {vertex // ¬ marked vertex})
    (commutes : ∀ vertex,
      labels.forward ((markedComplementPermutation first marked firstFixed).forward vertex) =
        (markedComplementPermutation second marked secondFixed).forward (labels.forward vertex))
    (vertex : V) :
    (extendMarkedComplementLabels marked labels).forward (first.forward vertex) =
      second.forward ((extendMarkedComplementLabels marked labels).forward vertex) := by
  classical
  by_cases selected : marked vertex
  · rw [firstFixed vertex selected, extended_marked_label_fixed marked labels vertex selected,
      secondFixed vertex selected]
  · have nextUnmarked : ¬ marked (first.forward vertex) :=
      fun next => selected ((fixedMarkedPredicate first marked firstFixed).property vertex |>.mpr next)
    have transported := congrArg Subtype.val (commutes ⟨vertex, selected⟩)
    change (labels.forward ⟨first.forward vertex, _⟩).val =
      second.forward (labels.forward ⟨vertex, selected⟩).val at transported
    simp only [extendMarkedComplementLabels, dif_neg selected, dif_neg nextUnmarked]
    exact transported

noncomputable def markedInventoryConjugacy (vertices : FiniteListing V) (marked : V → Prop)
    (first second : LabelIso V V)
    (firstFixed : ∀ vertex, marked vertex → first.forward vertex = vertex)
    (secondFixed : ∀ vertex, marked vertex → second.forward vertex = vertex)
    (same : markedPermutationInventory vertices marked first firstFixed =
      markedPermutationInventory vertices marked second secondFixed) : LabelIso V V :=
  extendMarkedComplementLabels marked
    (actualCycleInventoryConjugacy (markedComplementListing vertices marked) (markedComplementListing vertices marked)
      (markedComplementPermutation first marked firstFixed)
      (markedComplementPermutation second marked secondFixed) same)

theorem marked_inventory_conjugacy_fixed (vertices : FiniteListing V) (marked : V → Prop)
    (first second : LabelIso V V)
    (firstFixed : ∀ vertex, marked vertex → first.forward vertex = vertex)
    (secondFixed : ∀ vertex, marked vertex → second.forward vertex = vertex)
    (same : markedPermutationInventory vertices marked first firstFixed =
      markedPermutationInventory vertices marked second secondFixed)
    (vertex : V) (selected : marked vertex) :
    (markedInventoryConjugacy vertices marked first second firstFixed secondFixed same).forward vertex = vertex :=
  extended_marked_label_fixed marked _ vertex selected

theorem marked_inventory_conjugacy_commutes (vertices : FiniteListing V) (marked : V → Prop)
    (first second : LabelIso V V)
    (firstFixed : ∀ vertex, marked vertex → first.forward vertex = vertex)
    (secondFixed : ∀ vertex, marked vertex → second.forward vertex = vertex)
    (same : markedPermutationInventory vertices marked first firstFixed =
      markedPermutationInventory vertices marked second secondFixed) (vertex : V) :
    (markedInventoryConjugacy vertices marked first second firstFixed secondFixed same).forward
      (first.forward vertex) =
      second.forward ((markedInventoryConjugacy vertices marked first second firstFixed secondFixed same).forward vertex) :=
  extended_marked_label_commutes marked first second firstFixed secondFixed _
    (actual_cycle_inventory_conjugacy_commutes (markedComplementListing vertices marked)
      (markedComplementListing vertices marked) (markedComplementPermutation first marked firstFixed)
      (markedComplementPermutation second marked secondFixed) same) vertex

end ReducibleFlow.Formal


