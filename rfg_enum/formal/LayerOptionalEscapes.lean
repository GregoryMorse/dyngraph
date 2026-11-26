module
public import BooleanChoiceHistograms

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {F : Type w}

open Classical

abbrev LayerOptionalEscapeSource (value : LayerTrackedValues F) := {f : F // value.degree f ≠ 0}

noncomputable def layerOptionalEscapeSourceListing (frees : FiniteListing F) (value : LayerTrackedValues F) :
    FiniteListing (LayerOptionalEscapeSource value) := subtypeListing frees (fun f => value.degree f ≠ 0)

def layerOptionalEscapePredicate (value : LayerTrackedValues F) (escape : LayerTrackedEscapeBits value) :
    LayerOptionalEscapeSource value → Prop := fun f => escape.val f.val = true

noncomputable def layerOptionalEscapeFromPredicate (value : LayerTrackedValues F)
    (chosen : LayerOptionalEscapeSource value → Prop) : LayerTrackedEscapeBits value :=
  ⟨fun f => if zero : value.degree f = 0 then true else decide (chosen ⟨f, zero⟩),
    fun f zero => by simp [zero]⟩

theorem layer_optional_escape_predicate_inverse (value : LayerTrackedValues F)
    (escape : LayerTrackedEscapeBits value) :
    layerOptionalEscapeFromPredicate value (layerOptionalEscapePredicate value escape) = escape := by
  apply Subtype.ext
  funext f
  by_cases zero : value.degree f = 0
  · simp [layerOptionalEscapeFromPredicate, zero, escape.property f zero]
  · cases bit : escape.val f <;>
      simp [layerOptionalEscapeFromPredicate, layerOptionalEscapePredicate, zero, bit]

theorem layer_optional_escape_from_predicate_inverse (value : LayerTrackedValues F)
    (chosen : LayerOptionalEscapeSource value → Prop) :
    layerOptionalEscapePredicate value (layerOptionalEscapeFromPredicate value chosen) = chosen := by
  funext f
  apply propext
  simp [layerOptionalEscapePredicate, layerOptionalEscapeFromPredicate, f.property]

noncomputable def layerOptionalEscapeLabels (value : LayerTrackedValues F) :
    LabelIso (LayerTrackedEscapeBits value) (LayerOptionalEscapeSource value → Prop) where
  forward := layerOptionalEscapePredicate value
  backward := layerOptionalEscapeFromPredicate value
  left_inverse := layer_optional_escape_predicate_inverse value
  right_inverse := layer_optional_escape_from_predicate_inverse value

noncomputable def layerTrackedDegreeCap (frees : FiniteListing F) (value : LayerTrackedValues F) : Nat :=
  listNatMaximum (frees.elements.map value.degree)

theorem layer_tracked_degree_cap_bound (frees : FiniteListing F) (value : LayerTrackedValues F) (f : F) :
    value.degree f ≤ layerTrackedDegreeCap frees value := by
  apply list_nat_maximum_member
  exact List.mem_map.mpr ⟨f, frees.complete f, rfl⟩

abbrev LayerEscapeClass (cap : Nat) := Fin (cap + 1) × Bool

def layerEscapeClassListing (cap : Nat) : FiniteListing (LayerEscapeClass cap) :=
  productListing (finListing (cap + 1)) boolListing

noncomputable def layerEscapeBaseTag (value : LayerTrackedValues F) (cap : Nat)
    (bounded : ∀ f, value.degree f ≤ cap) (f : F) : LayerEscapeClass cap :=
  (⟨value.degree f, Nat.lt_succ_of_le (bounded f)⟩, decide (value.returnShots f ≠ 0))

noncomputable def layerOptionalEscapeTag (value : LayerTrackedValues F) (cap : Nat)
    (bounded : ∀ f, value.degree f ≤ cap) : LayerOptionalEscapeSource value → LayerEscapeClass cap :=
  fun f => layerEscapeBaseTag value cap bounded f.val

def layerEscapeTagBefore {cap : Nat} (tag : LayerEscapeClass cap) : Nat × Bool := (tag.fst.val, tag.snd)

def layerEscapeTagAfter {cap : Nat} (tag : LayerEscapeClass cap) : Nat × Bool := (tag.fst.val + 1, tag.snd)

theorem layer_optional_escape_refined_key (value : LayerTrackedValues F) (cap : Nat)
    (bounded : ∀ f, value.degree f ≤ cap) (escape : LayerTrackedEscapeBits value)
    (f : LayerOptionalEscapeSource value) :
    layerTrackedFreeKey value escape f.val =
      if layerOptionalEscapePredicate value escape f then
        layerEscapeTagAfter (layerOptionalEscapeTag value cap bounded f)
      else layerEscapeTagBefore (layerOptionalEscapeTag value cap bounded f) := by
  cases bit : escape.val f.val <;>
    simp [layerTrackedFreeKey, layerOptionalEscapePredicate, layerOptionalEscapeTag, layerEscapeBaseTag,
      layerEscapeTagBefore, layerEscapeTagAfter, bitValue, bit]

end ReducibleFlow.Formal

