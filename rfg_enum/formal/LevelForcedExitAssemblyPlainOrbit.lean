module
public import LevelForcedExitAssemblyPlainCoefficients

@[expose] public section

/-! Genuine complete numeric exit-mask/orbit/memo execution for the
forced-exit assembly coefficient. The original family proves nonnegativity. -/
namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

def levelForcedExitAssemblyPlainOrbitQuery [DecidableEq C] (cones : FiniteListing C)
    (allowed forced : C → Bool) (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) : Int :=
  ((computablePiListing cones (fun _ => boolListing) (fun _ => false)).elements.map (fun up =>
    if levelForcedExitMaskCheck cones forced up = true then
      layerPlainProductionGeneratedOrbitQuery cones allowed up physical returnPresent key else 0)).sum

def levelForcedExitAssemblyPlainOrbitCount [DecidableEq C] (cones : FiniteListing C)
    (allowed forced : C → Bool) (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) : Nat :=
  (levelForcedExitAssemblyPlainOrbitQuery cones allowed forced physical returnPresent key).toNat

theorem level_forced_exit_assembly_plain_orbit_query [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed forced : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) :
    levelForcedExitAssemblyPlainOrbitQuery cones allowed forced (frees.elements.length - bitValue ret.isSome) ret.isSome key =
      (levelForcedExitAssemblyPlainCoefficient cones frees allowed forced ret key : Int) := by
  apply Eq.trans _ (level_forced_exit_assembly_plain_mask_sum cones frees allowed forced ret key)
  unfold levelForcedExitAssemblyPlainOrbitQuery
  apply congrArg List.sum
  apply List.map_congr_left
  intro up _
  by_cases accepted : levelForcedExitMaskCheck cones forced up = true
  · rw [ite_eq_left accepted, ite_eq_left accepted]
    exact layer_plain_production_generated_orbit_query_assembly cones frees allowed up ret key
  · rw [ite_eq_right accepted, ite_eq_right accepted]

theorem level_forced_exit_assembly_plain_orbit_nonnegative [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed forced : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) :
    0 ≤ levelForcedExitAssemblyPlainOrbitQuery cones allowed forced
      (frees.elements.length - bitValue ret.isSome) ret.isSome key := by
  rw [level_forced_exit_assembly_plain_orbit_query cones frees allowed forced ret key]
  omega

theorem level_forced_exit_assembly_plain_orbit_count [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed forced : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) :
    levelForcedExitAssemblyPlainOrbitCount cones allowed forced (frees.elements.length - bitValue ret.isSome) ret.isSome key =
      levelForcedExitAssemblyPlainCoefficient cones frees allowed forced ret key := by
  unfold levelForcedExitAssemblyPlainOrbitCount
  rw [level_forced_exit_assembly_plain_orbit_query cones frees allowed forced ret key]
  rfl

def levelSlotRecursiveAssemblyCoefficient {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) : Nat :=
  levelForcedExitAssemblyPlainOrbitCount (finListing c)
    (fun i => levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)
    (fun i => (signatures i).absorbed) (freeCount - bitValue returnPresent) returnPresent key

theorem level_slot_recursive_assembly_coefficient {c freeCount : Nat} (signatures : Fin c → LevelSlotSignature)
    (ret : Option (Fin freeCount)) (key : Nat × Nat × Bool) :
    levelSlotRecursiveAssemblyCoefficient signatures freeCount ret.isSome key =
      levelForcedExitAssemblyPlainCoefficient (finListing c) (finListing freeCount)
        (fun i => levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)
        (fun i => (signatures i).absorbed) ret key := by
  have counted := level_forced_exit_assembly_plain_orbit_count (finListing c) (finListing freeCount)
    (fun i => levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)
    (fun i => (signatures i).absorbed) ret key
  rw [fin_listing_length] at counted
  exact counted

end ReducibleFlow.Formal

