module
public import NativeTagFiberLabels
public import CoverDegreeCounting
public import FiberSelectionVectorRealization

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def nativeForcedPopulation (vertices : FiniteListing V) (allowed : V → Bool) : Nat :=
  (vertices.elements.filter (fun vertex => !allowed vertex)).length

/-- Every forced label is selected; the remaining requested labels are
the first optional labels in their supplied finite bucket order. -/
def nativeCoverMask [DecidableEq V] (vertices : FiniteListing V) (allowed : V → Bool)
    (count : Nat) (vertex : V) : Bool :=
  if optional : allowed vertex = true then
    decide (((nativeListingLabels (V := {v : V // allowed v = true})
      (nativeTagFiberListing vertices allowed true)).forward ⟨vertex, optional⟩).val <
        count - nativeForcedPopulation vertices allowed)
  else true

theorem native_cover_mask_forced [DecidableEq V] (vertices : FiniteListing V) (allowed : V → Bool)
    (count : Nat) (vertex : V) (forced : ¬ allowed vertex = true) :
    nativeCoverMask vertices allowed count vertex = true := dite_eq_right forced

theorem native_forced_population_semantic (vertices : FiniteListing V) (allowed : V → Bool) :
    selectionSize vertices.elements (fun vertex => ¬ allowed vertex = true) = nativeForcedPopulation vertices allowed := by
  classical
  unfold selectionSize nativeForcedPopulation
  apply congrArg (fun test : V → Bool => (vertices.elements.filter test).length)
  funext vertex
  simp

theorem native_optional_population (vertices : FiniteListing V) (allowed : V → Bool) :
    (nativeTagFiberListing vertices allowed true).elements.length + nativeForcedPopulation vertices allowed =
      vertices.elements.length := by
  have split := selection_size_complement vertices.elements (fun vertex => allowed vertex = true)
  have optional : selectionSize vertices.elements (fun vertex => allowed vertex = true) =
      (nativeTagFiberListing vertices allowed true).elements.length :=
    (selection_size_listing vertices _).symm.trans
      (listing_length_independent (tagFiberListing vertices allowed true) (nativeTagFiberListing vertices allowed true))
  rw [optional, native_forced_population_semantic] at split
  omega

theorem native_listing_prefix_size [DecidableEq V] (vertices : FiniteListing V) (limit : Nat)
    (bounded : limit ≤ vertices.elements.length) :
    selectionSize vertices.elements (fun vertex => ((nativeListingLabels vertices).forward vertex).val < limit) = limit := by
  have transported := selection_size_marked_relabel vertices (finListing vertices.elements.length)
    (nativeListingLabels vertices) (fun vertex => ((nativeListingLabels vertices).forward vertex).val < limit)
    (fun digit => digit.val < limit) (fun _ => Iff.rfl)
  exact transported.trans (selection_size_fin_prefix vertices.elements.length limit bounded)

def nativeCoverOptionalLabels (allowed : V → Bool) :
    LabelIso {vertex : V // ¬ ¬ allowed vertex = true} (TagFiber allowed true) where
  forward vertex := ⟨vertex.val, by simpa using vertex.property⟩
  backward vertex := ⟨vertex.val, fun absent => absent vertex.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

/-- The native forced-plus-prefix allocation realizes every feasible
requested size, including empty optional buckets and both boundary sizes. -/
theorem native_cover_mask_size [DecidableEq V] (vertices : FiniteListing V) (allowed : V → Bool)
    (count : Nat) (lower : nativeForcedPopulation vertices allowed ≤ count)
    (upper : count ≤ vertices.elements.length) :
    selectionSize vertices.elements (fun vertex => nativeCoverMask vertices allowed count vertex = true) = count := by
  let required := fun vertex => ¬ allowed vertex = true
  let cover : CoverPredicate required :=
    ⟨fun vertex => nativeCoverMask vertices allowed count vertex = true,
      fun vertex forced => native_cover_mask_forced vertices allowed count vertex forced⟩
  have split := cover_selected_size vertices required cover
  have population := native_optional_population vertices allowed
  have remainder : count - nativeForcedPopulation vertices allowed ≤
      (nativeTagFiberListing vertices allowed true).elements.length := by omega
  have optional := selection_size_marked_relabel
    (subtypeListing vertices (fun vertex => ¬ required vertex)) (nativeTagFiberListing vertices allowed true)
    (nativeCoverOptionalLabels allowed) (coverComplement required cover)
    (fun vertex => ((nativeListingLabels (V := {v : V // allowed v = true})
      (nativeTagFiberListing vertices allowed true)).forward vertex).val < count - nativeForcedPopulation vertices allowed)
    (by
      intro vertex
      have yes : allowed vertex.val = true := (nativeCoverOptionalLabels allowed).forward vertex |>.property
      change _ ↔ nativeCoverMask vertices allowed count vertex.val = true
      unfold nativeCoverMask
      rw [dite_eq_left yes]
      simp only [decide_eq_true_eq]
      rfl)
  have exactPrefix := native_listing_prefix_size
    (V := {v : V // allowed v = true}) (nativeTagFiberListing vertices allowed true)
    (count - nativeForcedPopulation vertices allowed) remainder
  have total := split.trans
    (congrArg (fun number => selectionSize vertices.elements required + number) (optional.trans exactPrefix))
  have forced := native_forced_population_semantic vertices allowed
  change selectionSize vertices.elements (fun vertex => nativeCoverMask vertices allowed count vertex = true) =
    selectionSize vertices.elements required + (count - nativeForcedPopulation vertices allowed) at total
  change selectionSize vertices.elements required = nativeForcedPopulation vertices allowed at forced
  omega

theorem native_cover_population_bounds (vertices : FiniteListing V) (allowed : V → Bool)
    (chosen : V → Prop) (covers : ∀ vertex, ¬ allowed vertex = true → chosen vertex) :
    nativeForcedPopulation vertices allowed ≤ selectionSize vertices.elements chosen ∧
      selectionSize vertices.elements chosen ≤ vertices.elements.length := by
  have split := cover_selected_size vertices (fun vertex => ¬ allowed vertex = true) ⟨chosen, covers⟩
  change selectionSize vertices.elements chosen =
    selectionSize vertices.elements (fun vertex => ¬ allowed vertex = true) + _ at split
  have forced := native_forced_population_semantic vertices allowed
  have upper := selection_size_bound vertices.elements chosen
  constructor <;> omega

end ReducibleFlow.Formal

