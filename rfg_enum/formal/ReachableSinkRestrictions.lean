module
public import HeaderSinkRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}

theorem reachable_layer_marked_sinks_iff (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : B → I → Prop)
    (leftMarks : I → Prop) (rightMarks : J → Prop) :
    MarkedHeaderSinks (Sum.map leftOwner rightOwner) (reachableLayerHeaderEdges left right cross)
        (Sum.elim leftMarks rightMarks) ↔
      MarkedHeaderSinks leftOwner left leftMarks ∧
      MarkedHeaderSinks rightOwner right rightMarks ∧
      (∀ tail head, rightMarks (rightOwner tail) → ¬ cross tail head) := by
  rw [marked_header_sinks_tail_iff, marked_header_sinks_tail_iff, marked_header_sinks_tail_iff]
  constructor
  · intro noExit
    exact ⟨(fun tail head mark edge => noExit (.inl tail) (.inl head) mark edge),
      (fun tail head mark edge => noExit (.inr tail) (.inr head) mark edge),
      (fun tail head mark edge => noExit (.inr tail) (.inl head) mark edge)⟩
  · intro ⟨leftNoExit, rightNoExit, crossNoExit⟩ tail head mark edge
    cases tail with
    | inl tail =>
      cases head with
      | inl head => exact leftNoExit tail head mark edge
      | inr head => exact edge
    | inr tail =>
      cases head with
      | inl head => exact crossNoExit tail head mark edge
      | inr head => exact rightNoExit tail head mark edge

abbrev RestrictedSinkCross (owner : B → J) (marked : J → Prop) (I : Type v) :=
  {cross : B × I → Prop // ∀ tail head, marked (owner tail) → ¬ cross (tail, head)}

noncomputable def restrictedSinkCrossListing (tails : FiniteListing B) (heads : FiniteListing I)
    (owner : B → J) (marked : J → Prop) : FiniteListing (RestrictedSinkCross owner marked I) :=
  subtypeListing (predicateListing (productListing tails heads).elements (productListing tails heads).complete) _

def restrictedSinkCrossEncode (owner : B → J) (marked : J → Prop)
    (cross : RestrictedSinkCross owner marked I) : {tail : B // ¬ marked (owner tail)} × I → Prop :=
  fun pair => cross.val (pair.fst.val, pair.snd)

noncomputable def restrictedSinkCrossDecode (owner : B → J) (marked : J → Prop)
    (bits : {tail : B // ¬ marked (owner tail)} × I → Prop) : RestrictedSinkCross owner marked I := by
  classical
  exact ⟨fun pair => if allowed : ¬ marked (owner pair.fst) then bits (⟨pair.fst, allowed⟩, pair.snd) else False,
    fun tail head mark => by
      change ¬ (if allowed : ¬ marked (owner tail) then bits (⟨tail, allowed⟩, head) else False)
      rw [dif_neg (fun absent => absent mark)]
      exact False.elim⟩

theorem restricted_sink_cross_decode_encode (owner : B → J) (marked : J → Prop)
    (cross : RestrictedSinkCross owner marked I) :
    restrictedSinkCrossDecode owner marked (restrictedSinkCrossEncode owner marked cross) = cross := by
  classical
  apply Subtype.ext
  funext pair
  change (if allowed : ¬ marked (owner pair.fst) then cross.val (pair.fst, pair.snd) else False) = cross.val pair
  by_cases allowed : ¬ marked (owner pair.fst)
  · rw [dif_pos allowed]
  · rw [dif_neg allowed]
    apply propext
    exact ⟨False.elim, cross.property pair.fst pair.snd (Classical.byContradiction allowed)⟩

theorem restricted_sink_cross_encode_decode (owner : B → J) (marked : J → Prop)
    (bits : {tail : B // ¬ marked (owner tail)} × I → Prop) :
    restrictedSinkCrossEncode owner marked (restrictedSinkCrossDecode owner marked bits) = bits := by
  classical
  funext pair
  change (if allowed : ¬ marked (owner pair.fst.val) then bits (⟨pair.fst.val, allowed⟩, pair.snd) else False) = bits pair
  rw [dif_pos pair.fst.property]

theorem restricted_sink_cross_count (tails : FiniteListing B) (heads : FiniteListing I)
    (owner : B → J) (marked : J → Prop) :
    finiteCardinality ⟨restrictedSinkCrossListing tails heads owner marked⟩ =
      2 ^ ((subtypeListing tails (fun tail => ¬ marked (owner tail))).elements.length * heads.elements.length) := by
  let allowed := subtypeListing tails (fun tail => ¬ marked (owner tail))
  let pairs := productListing allowed heads
  let predicates := predicateListing pairs.elements pairs.complete
  rw [cardinality_bijection _ ⟨predicates⟩
    (restrictedSinkCrossEncode owner marked) (restrictedSinkCrossDecode owner marked)
    (restricted_sink_cross_decode_encode owner marked) (restricted_sink_cross_encode_decode owner marked),
    cardinality_predicates pairs]
  exact congrArg (fun n => 2 ^ n) (listProduct_length _ _)

end ReducibleFlow.Formal

