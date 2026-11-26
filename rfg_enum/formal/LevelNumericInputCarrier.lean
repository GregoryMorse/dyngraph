module
public import LevelMarkedInputColorInventory

@[expose] public section

/-! A canonical numeric label carrier for ORIGINAL recursive inputs.
Entry and physical return have separate colors; no graph enumeration occurs. -/
namespace ReducibleFlow.Formal

def levelNumericInputColorListing : FiniteListing LevelNumericInputColor where
  elements := [.inl false, .inl true, .inr none, .inr (some false), .inr (some true)]
  nodup := by decide
  complete := by
    intro color
    cases color with
    | inl flag => cases flag <;> simp
    | inr value => cases value with
      | none => simp
      | some flag => cases flag <;> simp

def levelNumericInputPopulation (dimension markBudget childBudget : Nat) (returned : Bool) : LevelNumericInputColor → Nat
  | .inl false => 1
  | .inl true => bitValue returned
  | .inr none => dimension - markBudget - childBudget - bitValue returned
  | .inr (some false) => markBudget
  | .inr (some true) => childBudget

abbrev LevelNumericInputVertex (dimension markBudget childBudget : Nat) (returned : Bool) :=
  Sigma (fun color => Fin (levelNumericInputPopulation dimension markBudget childBudget returned color))

def levelNumericInputListing (dimension markBudget childBudget : Nat) (returned : Bool) :
    FiniteListing (LevelNumericInputVertex dimension markBudget childBudget returned) :=
  sigmaListing levelNumericInputColorListing (fun color => finListing (levelNumericInputPopulation dimension markBudget childBudget returned color))

def levelNumericInputEntry (dimension markBudget childBudget : Nat) (returned : Bool) :
    LevelNumericInputVertex dimension markBudget childBudget returned := ⟨.inl false, ⟨0, Nat.zero_lt_succ 0⟩⟩

def levelNumericInputReturn (dimension markBudget childBudget : Nat) :
    (returned : Bool) → Option (LevelNumericInputVertex dimension markBudget childBudget returned)
  | false => none
  | true => some ⟨.inl true, ⟨0, Nat.zero_lt_succ 0⟩⟩

def LevelNumericInputMark {dimension markBudget childBudget : Nat} {returned : Bool}
    (vertex : LevelNumericInputVertex dimension markBudget childBudget returned) : Prop := vertex.fst = .inr (some false)

def LevelNumericInputChild {dimension markBudget childBudget : Nat} {returned : Bool}
    (vertex : LevelNumericInputVertex dimension markBudget childBudget returned) : Prop := vertex.fst = .inr (some true)

def levelNumericInputColorFiberLabels (dimension markBudget childBudget : Nat) (returned : Bool) (color : LevelNumericInputColor) :
    LabelIso (Fin (levelNumericInputPopulation dimension markBudget childBudget returned color))
      (TagFiber (fun vertex : LevelNumericInputVertex dimension markBudget childBudget returned => vertex.fst) color) where
  forward := fun value => ⟨⟨color, value⟩, rfl⟩
  backward := by
    rintro ⟨⟨coordinate, value⟩, same⟩
    cases same
    exact value
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨⟨coordinate, value⟩, same⟩
    cases same
    rfl

theorem level_numeric_input_color_fiber_size (dimension markBudget childBudget : Nat) (returned : Bool) (color : LevelNumericInputColor) :
    (tagFiberListing (levelNumericInputListing dimension markBudget childBudget returned) (fun vertex => vertex.fst) color).elements.length =
      levelNumericInputPopulation dimension markBudget childBudget returned color := by
  let labels := levelNumericInputColorFiberLabels dimension markBudget childBudget returned color
  have same := bijection_listing_length (finListing (levelNumericInputPopulation dimension markBudget childBudget returned color))
    (tagFiberListing (levelNumericInputListing dimension markBudget childBudget returned) (fun vertex => vertex.fst) color)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [fin_listing_length] at same
  exact same.symm

theorem level_numeric_input_entry_unique (dimension markBudget childBudget : Nat) (returned : Bool)
    (vertex : LevelNumericInputVertex dimension markBudget childBudget returned) (color : vertex.fst = .inl false) :
    vertex = levelNumericInputEntry dimension markBudget childBudget returned := by
  rcases vertex with ⟨coordinate, value⟩
  cases color
  have bound := value.isLt
  change value.val < 1 at bound
  have zero : value = ⟨0, Nat.zero_lt_succ 0⟩ := by
    apply Fin.ext
    change value.val = 0
    omega
  cases zero
  rfl

theorem level_numeric_input_return_color (dimension markBudget childBudget : Nat) (returned : Bool)
    (vertex : LevelNumericInputVertex dimension markBudget childBudget returned) :
    levelNumericInputReturn dimension markBudget childBudget returned = some vertex ↔ vertex.fst = .inl true := by
  cases returned with
  | false =>
      constructor
      · intro same
        cases same
      · intro color
        rcases vertex with ⟨coordinate, value⟩
        cases color
        have bound := value.isLt
        change value.val < 0 at bound
        omega
  | true =>
      constructor
      · intro same
        exact (congrArg Sigma.fst (Option.some.inj same)).symm
      · intro color
        rcases vertex with ⟨coordinate, value⟩
        cases color
        have bound := value.isLt
        change value.val < 1 at bound
        have zero : value = ⟨0, Nat.zero_lt_succ 0⟩ := by
          apply Fin.ext
          change value.val = 0
          omega
        cases zero
        rfl

theorem level_numeric_input_return_flag (dimension markBudget childBudget : Nat) (returned : Bool) :
    (levelNumericInputReturn dimension markBudget childBudget returned).isSome = returned := by
  cases returned <;> rfl

end ReducibleFlow.Formal

