module
public import LevelNativeChildReturnSource

@[expose] public section

/-! Original child FULL out-degrees are recovered from the native relative
degree/return-shot key. Impossible tags and all-size support are proved. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelActualFullChildKeyHistogram (listing : FiniteListing V) (E : V → V → Prop)
    (ret : Option V) (children : V → Prop) (tag : Nat × Bool) : Nat :=
  selectionSize listing.elements (fun vertex => children vertex ∧
    (bipartiteOutDegree listing E vertex, levelActualReturnShot E ret vertex) = tag)

theorem level_actual_full_child_histogram_relative (listing : FiniteListing V) (E : V → V → Prop)
    (ret : Option V) (children : V → Prop) (tag : Nat × Bool) (feasible : bitValue tag.2 ≤ tag.1) :
    levelActualFullChildKeyHistogram listing E ret children tag =
      levelActualChildKeyHistogram listing E ret children (tag.1 - bitValue tag.2, tag.2) := by
  unfold levelActualFullChildKeyHistogram levelActualChildKeyHistogram
  apply congrArg (fun chosen => selectionSize listing.elements chosen)
  funext vertex
  apply propext
  constructor
  · rintro ⟨child, key⟩
    have degree := congrArg Prod.fst key
    have shot := congrArg Prod.snd key
    dsimp only at degree shot
    have split := level_actual_out_degree_split listing E ret vertex
    rw [shot] at split
    exact ⟨child, Prod.ext (by omega) shot⟩
  · rintro ⟨child, key⟩
    have degree := congrArg Prod.fst key
    have shot := congrArg Prod.snd key
    dsimp only at degree shot
    have split := level_actual_out_degree_split listing E ret vertex
    rw [shot] at split
    exact ⟨child, Prod.ext (by omega) shot⟩

theorem level_actual_full_child_histogram_impossible (listing : FiniteListing V) (E : V → V → Prop)
    (ret : Option V) (children : V → Prop) (tag : Nat × Bool) (impossible : tag.1 < bitValue tag.2) :
    levelActualFullChildKeyHistogram listing E ret children tag = 0 := by
  apply (selection_size_zero_iff_absent listing _).mpr
  rintro vertex ⟨_, key⟩
  have degree := congrArg Prod.fst key
  have shot := congrArg Prod.snd key
  dsimp only at degree shot
  have split := level_actual_out_degree_split listing E ret vertex
  rw [shot] at split
  omega

theorem level_loopless_full_child_histogram_support (listing : FiniteListing V) (E : V → V → Prop)
    (loopless : Loopless E) (ret : Option V) (children : V → Prop) (tag : Nat × Bool)
    (outside : listing.elements.length - 1 < tag.1) :
    levelActualFullChildKeyHistogram listing E ret children tag = 0 := by
  apply (selection_size_zero_iff_absent listing _).mpr
  rintro vertex ⟨_, key⟩
  have degree := congrArg Prod.fst key
  dsimp only at degree
  have bound := level_loopless_full_degree_bound listing E loopless vertex
  rw [degree] at bound
  omega

def levelFiniteFullChildHistogram {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi)
    (tag : LevelBoundedDegreeShot parentSize) : Nat :=
  if feasible : bitValue tag.2 ≤ tag.1.val then
    (key.2.1 (⟨tag.1.val - bitValue tag.2, by have bound := tag.1.isLt; omega⟩, tag.2)).val
  else 0

theorem level_actual_finite_full_child_histogram (listing : FiniteListing V) (h : V) (children : V → Prop) (ret : Option V)
    (E : V → V → Prop) (loopless : Loopless E) (tag : LevelBoundedDegreeShot (listing.elements.length - 1)) :
    levelFiniteFullChildHistogram (levelActualFiniteRefinedKey listing h children ret E loopless) tag =
      levelActualFullChildKeyHistogram listing E ret children (tag.1.val, tag.2) := by
  by_cases feasible : bitValue tag.2 ≤ tag.1.val
  · rw [levelFiniteFullChildHistogram, dite_eq_left feasible,
      level_actual_full_child_histogram_relative listing E ret children (tag.1.val, tag.2) feasible]
    rfl
  · rw [levelFiniteFullChildHistogram, dite_eq_right feasible,
      level_actual_full_child_histogram_impossible listing E ret children (tag.1.val, tag.2) (by
        change tag.1.val < bitValue tag.2
        omega)]

end ReducibleFlow.Formal

