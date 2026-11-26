module
public import OrdinaryBFSDeletionDispatch

@[expose] public section

set_option autoImplicit false

/-! BFS:revised:accounting. Traverse the left chain once and share the
tail. Deletion uses the identity map for emission logs and pairs a child
with its owner when constructing the next prescan layer. The scalar
charge covers a cell read, the fixed tag operation, and one cell write. -/
namespace DynamicLexBFS.OrdinaryBFSListCharge
variable {α β : Type}

def mapOnto (tag : α → β) : List α → List β → List β × Nat
  | [], tail => (tail,1)
  | v::rest, tail =>
    let next := mapOnto tag rest tail
    (tag v :: next.1,next.2+5)

theorem mapped_onto (tag : α → β) (xs : List α) (tail : List β) :
    mapOnto tag xs tail = (xs.map tag ++ tail,5*xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons v rest ih =>
    simp only [mapOnto,ih,List.map_cons,List.cons_append,List.length_cons,Nat.mul_succ]

open OrdinaryBFSDeletionDispatch

theorem arm_emissions_le (step : Body α → α → Option (Body α)) (s : Body α) (xs : List α) :
    (runArm step s xs).written.length ≤ xs.length := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons v tail ih =>
    cases chose : step s v with
    | none =>
      simpa only [runArm,chose,List.length_cons] using Nat.le_trans (ih s) (Nat.le_succ tail.length)
    | some next =>
      simpa only [runArm,chose,List.length_cons] using Nat.succ_le_succ (ih next)

end DynamicLexBFS.OrdinaryBFSListCharge
