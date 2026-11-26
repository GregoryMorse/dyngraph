module
public import RecursivePlainScalar
public import FocusOrbitModels
public import LevelForcedExitAssemblyPlainOrbit

/-! Complete assembly coefficients for the recursive level formula. The
finite forest/mask sums call the closed numerical plain-layer recurrence;
there is no supplied graph-count function or assumed orbit representative. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u
set_option maxHeartbeats 0

/-- Both physical portal tests precede the closed initial-state evaluation. -/
def recursiveMaskedFocus {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (forest : RootedFocusForest C) (allowed up : C → Bool) (physical : Nat)
    (returned : Bool) (key : Nat×Nat×Bool) : Int :=
  if ∀ c, ¬ allowed c=true → ∃ a, forest.val a=some c then
    if (fun c => forest.val c=none)=(fun c => up c=true) then
      scalarPlainValue cones forest.val (layerPlainProductionRootCache C physical returned)
        key else 0 else 0

theorem recursive_masked_focus_native {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (forest : RootedFocusForest C) (allowed up : C → Bool) physical returned key :
    recursiveMaskedFocus cones forest allowed up physical returned key=
      layerPlainProductionMaskedRootQuery cones forest.val allowed up physical returned key := by
  rw [recursiveMaskedFocus,layer_plain_production_masked_query_spec]
  split
  · split
    · rw [scalar_plain_value_native cones forest.val _ (layer_plain_raw_root_cache_valid forest.val physical returned),
        plain_transfer_value_compiled,compressed_plain_value_native cones forest.val forest.property]
      exact (layer_plain_memo_root_lookup cones forest.val forest.property physical returned key).symm
    · rfl
  · rfl

/-- Ordinary finite sum over every actual acyclic focus map, once each. -/
def recursiveAllFocus {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (allowed up : C → Bool) (physical : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Int :=
  letI := focus_forests_finite cones
  populationSum (fun forest : RootedFocusForest C =>
    recursiveMaskedFocus cones forest allowed up physical returned key)

/-- Canonical optional return on exactly physical+returned free labels. -/
def recursiveAssemblyReturn (physical : Nat) (returned : Bool) :
    Option (Fin (physical+bitValue returned)) :=
  Bool.rec (motive := fun flag => Option (Fin (physical+bitValue flag)))
    none (some ⟨physical,Nat.lt_succ_self physical⟩) returned

theorem recursive_assembly_return_present (physical : Nat) (returned : Bool) :
    (recursiveAssemblyReturn physical returned).isSome=returned := by
  cases returned <;> rfl

theorem recursive_all_focus_native {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (allowed up : C → Bool) physical returned key :
    recursiveAllFocus cones allowed up physical returned key=
      layerPlainProductionGeneratedOrbitQuery cones allowed up physical returned key := by
  letI := focus_forests_finite cones
  have original := layer_plain_production_generated_orbit_query_all_focus cones
    (finListing (physical+bitValue returned)) allowed up (recursiveAssemblyReturn physical returned) key
  simp only [fin_listing_length,recursive_assembly_return_present,Nat.add_sub_cancel_right] at original
  rw [recursiveAllFocus,listing_sum (forestListing cones)]
  refine Eq.trans ?_ original
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  exact recursive_masked_focus_native cones forest allowed up physical returned key

/-- Sum every exit mask satisfying forced exits, then use the closed forest
sum. Truncation to Nat is justified by the original nonnegative census. -/
def recursiveForcedAssemblyCount (cones : Nat) (allowed forced : Fin cones → Bool)
    (physical : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Nat :=
  (populationSum (fun up : Fin cones → Bool =>
    if ∀ c, forced c=true → up c=true then
      recursiveAllFocus (finListing cones) allowed up physical returned key else 0)).toNat

theorem recursive_forced_assembly_native (cones : Nat) (allowed forced : Fin cones → Bool)
    physical returned key :
    recursiveForcedAssemblyCount cones allowed forced physical returned key=
      levelForcedExitAssemblyPlainOrbitCount (finListing cones) allowed forced physical returned key := by
  unfold recursiveForcedAssemblyCount levelForcedExitAssemblyPlainOrbitCount
  apply congrArg Int.toNat
  rw [listing_sum (computablePiListing (finListing cones) (fun _ => boolListing) (fun _ => false))]
  unfold levelForcedExitAssemblyPlainOrbitQuery
  apply congrArg List.sum
  apply List.map_congr_left
  intro up _
  by_cases accepted : ∀ c, forced c=true → up c=true
  · rw [ite_eq_left accepted,ite_eq_left ((level_forced_exit_mask_check _ _ _).mpr accepted)]
    exact recursive_all_focus_native (finListing cones) allowed up physical returned key
  · rw [ite_eq_right accepted,ite_eq_right (fun checked =>
      accepted ((level_forced_exit_mask_check _ _ _).mp checked))]

/-- The same primitive instantiated on a complete ordered cone signature. -/
def recursiveSlotAssembly {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Nat :=
  recursiveForcedAssemblyCount c
    (fun i => levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)
    (fun i => (signatures i).absorbed) (freeCount-bitValue returned) returned key

theorem recursive_slot_assembly_native {c : Nat} (signatures : Fin c → LevelSlotSignature)
    freeCount returned key : recursiveSlotAssembly signatures freeCount returned key=
      levelSlotRecursiveAssemblyCoefficient signatures freeCount returned key :=
  recursive_forced_assembly_native c _ _ _ _ _

end ReducibleFlow.Statement
