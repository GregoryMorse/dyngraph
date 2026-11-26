module
public import MarkedDAGArithmetic
public import CoverDegreeCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def bitValue : Bool → Nat
  | false => 0
  | true => 1

theorem bit_value_decide (P : Prop) [Decidable P] : bitValue (decide P) = if P then 1 else 0 := by
  by_cases hit : P <;> simp [hit, bitValue]

theorem prop_iff_bool_of_decide_eq (P : Prop) [Decidable P] (b : Bool) (same : decide P = b) :
    P ↔ b = true := by
  constructor
  · intro hit
    have yes : decide P = true := by simp [hit]
    exact same.symm.trans yes
  · intro yes
    exact of_decide_eq_true (same.trans yes)

abbrev MarkedDegreeCover (vertices : FiniteListing V) (required : Option V → Prop) (d : Nat) (s : Bool) :=
  {cover : CoverPredicate required // selectionSize (optionListing vertices).elements cover.val = d ∧
    decide (cover.val none) = s}

noncomputable def markedDegreeCoverListing (vertices : FiniteListing V) (required : Option V → Prop)
    (d : Nat) (s : Bool) : FiniteListing (MarkedDegreeCover vertices required d s) :=
  subtypeListing (coverPredicateListing (optionListing vertices) required) _

def insertMarkedCover (required : Option V → Prop) (s : Bool) (fed : required none → s = true)
    (cover : CoverPredicate (fun v => required (some v))) : CoverPredicate required :=
  ⟨fun v => match v with
    | none => s = true
    | some v => cover.val v, by
      intro v hit
      cases v with
      | none => exact fed hit
      | some v => exact cover.property v hit⟩

def restrictMarkedDegreeCover (vertices : FiniteListing V) (required : Option V → Prop) (d : Nat) (s : Bool)
    (cover : MarkedDegreeCover vertices required d s) :
    DegreeCover vertices (fun v => required (some v)) (d - bitValue s) := by
  have size := selection_size_option_split vertices cover.val.val
  rw [← bit_value_decide (cover.val.val none), cover.property.2, cover.property.1] at size
  refine ⟨⟨fun v => cover.val.val (some v), fun v hit => cover.val.property (some v) hit⟩, ?_⟩
  change selectionSize vertices.elements (fun v => cover.val.val (some v)) = d - bitValue s
  omega

def extendMarkedDegreeCover (vertices : FiniteListing V) (required : Option V → Prop) (d : Nat) (s : Bool)
    (fed : required none → s = true) (bounded : bitValue s ≤ d)
    (cover : DegreeCover vertices (fun v => required (some v)) (d - bitValue s)) :
    MarkedDegreeCover vertices required d s := by
  refine ⟨insertMarkedCover required s fed cover.val, ?_, ?_⟩
  · rw [selection_size_option_split]
    simp only [insertMarkedCover]
    rw [cover.property]
    cases s <;> simp [bitValue] at bounded ⊢ <;> omega
  · cases s <;> simp [insertMarkedCover]

theorem extend_restrict_marked_degree_cover (vertices : FiniteListing V) (required : Option V → Prop)
    (d : Nat) (s : Bool) (fed : required none → s = true) (bounded : bitValue s ≤ d)
    (cover : MarkedDegreeCover vertices required d s) :
    extendMarkedDegreeCover vertices required d s fed bounded
      (restrictMarkedDegreeCover vertices required d s cover) = cover := by
  apply Subtype.ext
  apply Subtype.ext
  funext v
  cases v with
  | none => exact propext (prop_iff_bool_of_decide_eq (cover.val.val none) s cover.property.2).symm
  | some v => rfl

theorem restrict_extend_marked_degree_cover (vertices : FiniteListing V) (required : Option V → Prop)
    (d : Nat) (s : Bool) (fed : required none → s = true) (bounded : bitValue s ≤ d)
    (cover : DegreeCover vertices (fun v => required (some v)) (d - bitValue s)) :
    restrictMarkedDegreeCover vertices required d s (extendMarkedDegreeCover vertices required d s fed bounded cover) =
      cover := Subtype.ext (Subtype.ext rfl)

theorem marked_degree_cover_bounds (vertices : FiniteListing V) (required : Option V → Prop)
    (d : Nat) (s : Bool) (cover : MarkedDegreeCover vertices required d s) :
    (required none → s = true) ∧ bitValue s ≤ d := by
  have size := selection_size_option_split vertices cover.val.val
  rw [← bit_value_decide (cover.val.val none), cover.property.2, cover.property.1] at size
  refine ⟨?_, by omega⟩
  intro needed
  have hit := cover.val.property none needed
  exact (prop_iff_bool_of_decide_eq (cover.val.val none) s cover.property.2).mp hit

theorem marked_degree_cover_count (vertices : FiniteListing V) (required : Option V → Prop) (d : Nat) (s : Bool) :
    finiteCardinality ⟨markedDegreeCoverListing vertices required d s⟩ =
      if (required none → s = true) ∧ bitValue s ≤ d then
        (if selectionSize vertices.elements (fun v => required (some v)) ≤ d - bitValue s then
          Binomial (vertices.elements.length - selectionSize vertices.elements (fun v => required (some v)))
            ((d - bitValue s) - selectionSize vertices.elements (fun v => required (some v))) else 0) else 0 := by
  by_cases allowed : (required none → s = true) ∧ bitValue s ≤ d
  · rw [if_pos allowed]
    rw [cardinality_bijection _ ⟨degreeCoverListing vertices (fun v => required (some v)) (d - bitValue s)⟩
      (restrictMarkedDegreeCover vertices required d s)
      (extendMarkedDegreeCover vertices required d s allowed.1 allowed.2)
      (extend_restrict_marked_degree_cover vertices required d s allowed.1 allowed.2)
      (restrict_extend_marked_degree_cover vertices required d s allowed.1 allowed.2), degree_cover_count]
  · rw [if_neg allowed]
    apply cardinality_empty
    intro cover
    exact allowed (marked_degree_cover_bounds vertices required d s cover)

end ReducibleFlow.Formal

