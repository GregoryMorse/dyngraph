module
public import NumericProfileAnchorCells

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def numericCycleAnchorFromList (profile : NumericCycleProfile) :
    List (Fin (profile.bound + 1)) → Option (NumericCycleProfileIndex profile)
  | [] => none
  | length :: rest =>
    if positive : 0 < profile.multiplicity length.val then
      some ⟨length, ⟨0, positive⟩⟩
    else numericCycleAnchorFromList profile rest

theorem numeric_cycle_anchor_from_list_none (profile : NumericCycleProfile)
    (lengths : List (Fin (profile.bound + 1))) :
    numericCycleAnchorFromList profile lengths = none ↔
      ∀ length, length ∈ lengths → profile.multiplicity length.val = 0 := by
  induction lengths with
  | nil => simp [numericCycleAnchorFromList]
  | cons length rest ih =>
    by_cases positive : 0 < profile.multiplicity length.val
    · rw [numericCycleAnchorFromList, dif_pos positive]
      constructor
      · intro impossible
        cases impossible
      · intro zero
        have atLength := zero length List.mem_cons_self
        omega
    · rw [numericCycleAnchorFromList, dif_neg positive, ih]
      have atLength : profile.multiplicity length.val = 0 := by omega
      constructor
      · intro zero target member
        rcases List.mem_cons.mp member with same | member
        · exact (congrArg (fun value : Fin (profile.bound + 1) => profile.multiplicity value.val) same).trans atLength
        · exact zero target member
      · intro zero target member
        exact zero target (List.mem_cons_of_mem length member)

def numericFirstCycleAnchor (profile : NumericCycleProfile) : Option (NumericCycleProfileIndex profile) :=
  numericCycleAnchorFromList profile (List.finRange (profile.bound + 1))

theorem numeric_first_cycle_anchor_none_iff (profile : NumericCycleProfile) :
    numericFirstCycleAnchor profile = none ↔ numericCycleProfileWeight profile = 0 := by
  rw [numeric_cycle_profile_weight_zero_inventory]
  unfold numericFirstCycleAnchor
  rw [numeric_cycle_anchor_from_list_none]
  constructor
  · intro zero
    funext length
    by_cases within : length ≤ profile.bound
    · exact zero ⟨length, Nat.lt_succ_of_le within⟩ (List.mem_finRange _)
    · exact profile.outside length (by omega)
  · intro zero length _
    exact congrFun zero length.val

def emptyInventoryCoefficientCell (output : NumericCycleProfile) : Nat :=
  if numericCycleProfileWeight output = 0 then 1 else 0

open Classical in
theorem empty_inventory_coefficient_cell_model (output : NumericCycleProfile) :
    emptyInventoryCoefficientCell output =
      if output.multiplicity = emptyEquivariantInventory then 1 else 0 := by
  unfold emptyInventoryCoefficientCell
  by_cases zero : numericCycleProfileWeight output = 0
  · have empty := (numeric_cycle_profile_weight_zero_inventory output).mp zero
    rw [if_pos zero, if_pos empty]
  · have nonempty : output.multiplicity ≠ emptyEquivariantInventory :=
      fun empty => zero ((numeric_cycle_profile_weight_zero_inventory output).mpr empty)
    rw [if_neg zero, if_neg nonempty]

def blockProfileTransitionCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (profile output : NumericCycleProfile) : Nat :=
  match numericFirstCycleAnchor profile with
  | none => emptyInventoryCoefficientCell output
  | some anchor => profileAnchoredBlockContentCell headers blocks profile anchor output

theorem block_profile_transition_cell_model (profile output : NumericCycleProfile) :
    blockProfileTransitionCell numericFixedHeaderTable
      (fun child inventory => numericEquivariantBlockTable child inventory.multiplicity) profile output =
        numericEquivariantBlockTable profile output.multiplicity := by
  unfold blockProfileTransitionCell
  cases choice : numericFirstCycleAnchor profile with
  | none =>
    rw [empty_inventory_coefficient_cell_model,
      numeric_equivariant_block_table_empty profile ((numeric_first_cycle_anchor_none_iff profile).mp choice)]
  | some anchor => exact profile_anchored_block_content_cell_model profile anchor output

theorem block_profile_transition_cell_smaller_lookup (profile output : NumericCycleProfile)
    (firstHeader secondHeader : NumericCycleProfile → Nat)
    (firstBlock secondBlock : NumericCycleProfile → NumericCycleProfile → Nat)
    (headers : ∀ child, numericCycleProfileWeight child < numericCycleProfileWeight profile → firstHeader child = secondHeader child)
    (blocks : ∀ child, numericCycleProfileWeight child < numericCycleProfileWeight profile → ∀ inventory,
      firstBlock child inventory = secondBlock child inventory) :
    blockProfileTransitionCell firstHeader firstBlock profile output =
      blockProfileTransitionCell secondHeader secondBlock profile output := by
  unfold blockProfileTransitionCell
  cases numericFirstCycleAnchor profile with
  | none => rfl
  | some anchor =>
    exact profile_anchored_block_content_cell_smaller_lookup
      profile anchor output firstHeader secondHeader firstBlock secondBlock headers blocks

end ReducibleFlow.Formal

