module
public import ClosedTowerStocks
public import ScalarClassArithmetic

/-! Closed tower coefficient producer using scalar signed picker arithmetic.
Every state, legal record, four-cell population, own word and child key is
unchanged. Equalities below transport the already checked all-orders engine. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u
set_option maxHeartbeats 0

def towerScalarRecord {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (record : LayerPlainProductionRecord cones focus cache)
    (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  if layerPlainProductionCacheFirstCheck cones cache=true then
    let transition := layerPlainProductionInitialTransition cones cache chosen fresh pickedReturn
    layerPlainProductionShiftLookup transition.snd key (lookup transition.fst)
  else scalarIncomingMass cones focus cache chosen fresh pickedReturn (fun summary =>
    scalarVectorClassStep cache chosen fresh pickedReturn summary lookup key)

def towerScalarStep {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  letI := scalar_records_finite cones focus cache
  populationSum (fun record : LayerPlainProductionRecord cones focus cache =>
    if layerPlainProductionFedRecordCheck cones focus cache record.val=true then
      (Binomial cache.unplacedPhysical record.val.snd.val : Int)*
        towerScalarRecord cones focus cache record lookup key else 0)

def towerScalarFuel {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (fuel : Nat) : ScalarPlainLookup C :=
  Nat.rec (fun cache key => scalarTerminalValue cones cache key)
    (fun _ prior cache key => scalarTerminalValue cones cache key+towerScalarStep cones focus cache prior key) fuel

def towerScalarValue {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (key : Nat×Nat×Bool) : Int :=
  towerScalarFuel cones focus (layerPlainProductionCacheRemaining cones cache) cache key

theorem tower_scalar_record_eq {C : Type u} [DecidableEq C] (cones : FiniteListing C) focus
    (cache : LayerPlainProductionCacheData C) record lookup key :
    towerScalarRecord cones focus cache record lookup key=scalarRecordStep cones focus cache record lookup key := by
  simp only [towerScalarRecord,scalarRecordStep,scalar_incoming_mass_native,scalar_vector_class_step_native]

theorem tower_scalar_step_eq {C : Type u} [DecidableEq C] (cones : FiniteListing C) focus
    (cache : LayerPlainProductionCacheData C) lookup key :
    towerScalarStep cones focus cache lookup key=scalarCheckedStep cones focus cache lookup key := by
  simp only [towerScalarStep,scalarCheckedStep,tower_scalar_record_eq]

theorem tower_scalar_fuel_eq {C : Type u} [DecidableEq C] (cones : FiniteListing C) focus fuel :
    towerScalarFuel cones focus fuel=scalarPlainFuel cones focus fuel := by
  induction fuel with
  | zero => funext cache key; exact scalar_terminal_value_native cones cache key
  | succ fuel ih =>
    change (fun cache key => scalarTerminalValue cones cache key+
      towerScalarStep cones focus cache (towerScalarFuel cones focus fuel) key)=_
    rw [ih]
    funext cache key
    rw [scalar_terminal_value_native,tower_scalar_step_eq]
    rfl

theorem tower_scalar_value_eq {C : Type u} [DecidableEq C] (cones : FiniteListing C) focus cache key :
    towerScalarValue cones focus cache key=scalarPlainValue cones focus cache key := by
  simp only [towerScalarValue,scalarPlainValue,tower_scalar_fuel_eq]

def towerMaskedFocus {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (forest : RootedFocusForest C) (allowed up : C → Bool) (physical : Nat)
    (returned : Bool) (key : Nat×Nat×Bool) : Int :=
  if ∀ c, ¬ allowed c=true → ∃ a,forest.val a=some c then
    if (fun c => forest.val c=none)=(fun c => up c=true) then
      towerScalarValue cones forest.val (layerPlainProductionRootCache C physical returned) key else 0 else 0

theorem tower_masked_focus_eq {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (forest : RootedFocusForest C) allowed up physical returned key :
    towerMaskedFocus cones forest allowed up physical returned key=
      recursiveMaskedFocus cones forest allowed up physical returned key := by
  unfold towerMaskedFocus recursiveMaskedFocus
  split_ifs <;> simp_all only [tower_scalar_value_eq]

def towerAllFocus {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (allowed up : C → Bool) (physical : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Int :=
  letI := focus_forests_finite cones
  populationSum (fun forest : RootedFocusForest C => towerMaskedFocus cones forest allowed up physical returned key)

def towerForcedAssembly (cones : Nat) (allowed forced : Fin cones → Bool)
    (physical : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Nat :=
  (populationSum (fun up : Fin cones → Bool => if ∀ c,forced c=true → up c=true then
    towerAllFocus (finListing cones) allowed up physical returned key else 0)).toNat

def towerSlotAssembly {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returned : Bool) (key : Nat×Nat×Bool) : Nat :=
  towerForcedAssembly c
    (fun i => levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)
    (fun i => (signatures i).absorbed) (freeCount-bitValue returned) returned key

theorem tower_slot_assembly_eq {c : Nat} (signatures : Fin c → LevelSlotSignature) freeCount returned key :
    towerSlotAssembly signatures freeCount returned key=recursiveSlotAssembly signatures freeCount returned key := by
  simp only [towerSlotAssembly,recursiveSlotAssembly,towerForcedAssembly,recursiveForcedAssemblyCount,
    towerAllFocus,recursiveAllFocus,tower_masked_focus_eq]

/-- All complete key words and every compatible own-escape mask. -/
def towerLevelConvolution {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returned : Bool) {bound childBudget : Nat}
    (target : LevelFiniteRefinedKey bound childBudget)
    (coefficients : ∀ i,LevelSlotRecursiveKey (signatures i) → Nat) : Nat :=
  populationSum (fun key : LevelAssemblyFinitePlainKey c freeCount =>
    towerSlotAssembly signatures freeCount returned (levelAssemblyFinitePlainKeyValue key)*
      populationSum (fun word : ∀ i,LevelSlotRecursiveKey (signatures i) =>
        populationProduct (fun i : Fin c => coefficients i (word i))*
          recursiveOwnMass signatures (levelAssemblyFinitePlainKeyValue key) word target))

theorem tower_level_convolution_eq {c : Nat} (signatures : Fin c → LevelSlotSignature)
    freeCount returned {bound childBudget : Nat} (target : LevelFiniteRefinedKey bound childBudget) coefficients :
    towerLevelConvolution signatures freeCount returned target coefficients=
      recursiveConvolution signatures freeCount returned target coefficients := by
  simp only [towerLevelConvolution,recursiveConvolution,tower_slot_assembly_eq]

def towerLevelStratum (parentSize marks children : Nat) (returned : Bool) (cones : Nat)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ word : LevelSlotSignatureWord parentSize cones,
      ∀ i,LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  letI := recursive_signatures_finite parentSize cones
  populationSum (fun word : LevelSlotSignatureWord parentSize cones =>
    recursiveCompleteLabels marks children (parentSize-marks-children-bitValue returned)
      returned (levelSlotSignatureWordList word)*
    towerLevelConvolution (fun i => (word.val i).val)
      (levelSlotRecursiveFreeCount parentSize (fun i => (word.val i).val))
      (levelSlotRecursiveResidualReturn returned (fun i => (word.val i).val)) target (coefficients word))/cones.factorial

def towerLevelOuter (parentSize marks children : Nat) (returned : Bool)
    {childBudget : Nat} (target : LevelFiniteRefinedKey parentSize childBudget)
    (coefficients : ∀ cones : Fin (parentSize+1),∀ word : LevelSlotSignatureWord parentSize cones.val,
      ∀ i,LevelSlotRecursiveKey (word.val i).val → Nat) : Nat :=
  populationSum (fun cones : Fin (parentSize+1) =>
    towerLevelStratum parentSize marks children returned cones.val target (coefficients cones))

theorem tower_level_outer_eq parentSize marks children returned {childBudget : Nat}
    (target : LevelFiniteRefinedKey parentSize childBudget) coefficients :
    towerLevelOuter parentSize marks children returned target coefficients=
      recursiveOuter parentSize marks children returned target coefficients := by
  simp only [towerLevelOuter,recursiveOuter,towerLevelStratum,recursiveStratum,tower_level_convolution_eq]

def towerLevelStep (prior : RecursiveLevelLookup) : RecursiveLevelLookup :=
  fun parentSize marks children returned target => if marks+children+bitValue returned≤parentSize then
    towerLevelOuter parentSize marks children returned target (fun _ word i key =>
      prior ((word.val i).val.size-1) (levelSlotRecursiveMarkBudget (word.val i).val)
        (levelSlotRecursiveChildBudget (word.val i).val) (word.val i).val.absorbed key) else 0

def towerLevelFuel (fuel : Nat) : RecursiveLevelLookup :=
  Nat.rec (fun _ _ _ _ _ => 0) (fun _ prior => towerLevelStep prior) fuel

def towerLevelValue (dimension marks children : Nat) (returned : Bool)
    (target : LevelFiniteRefinedKey dimension children) : Nat :=
  towerLevelFuel (dimension+1) dimension marks children returned target

theorem tower_level_step_eq (prior : RecursiveLevelLookup) : towerLevelStep prior=recursiveLevelStep prior := by
  funext dimension marks children returned target
  simp only [towerLevelStep,recursiveLevelStep,tower_level_outer_eq]

theorem tower_level_fuel_eq fuel : towerLevelFuel fuel=recursiveLevelFuel fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change towerLevelStep (towerLevelFuel fuel)=recursiveLevelStep (recursiveLevelFuel fuel)
    rw [ih,tower_level_step_eq]

theorem tower_level_value_eq dimension marks children returned target :
    towerLevelValue dimension marks children returned target=recursiveLevelValue dimension marks children returned target := by
  simp only [towerLevelValue,recursiveLevelValue,tower_level_fuel_eq]

def towerLevelMarginal (dimension marks children : Nat) (returned : Bool)
    (selected : LevelFiniteRefinedKey dimension children → Bool) : Nat :=
  populationSum (fun key : LevelFiniteRefinedKey dimension children =>
    if selected key then towerLevelFuel (dimension+1) dimension marks children returned key else 0)

/-- Complete named histogram coefficient, after exact orbit division. -/
def towerNamedCoefficient (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (returnIn : Nat) : Nat :=
  towerLevelMarginal dimension marks children returned (recursiveChildReturnCheck word returnIn)/recursiveWordMultiplicity word

theorem tower_named_coefficient_eq dimension marks children returned word returnIn :
    towerNamedCoefficient dimension marks children returned word returnIn=
      recursiveNamedCoefficient dimension marks children returned word returnIn := by
  simp only [towerNamedCoefficient,recursiveNamedCoefficient,towerLevelMarginal,recursiveLevelMarginal,
    recursiveLevelValue,tower_level_fuel_eq]

def towerRootLevelCoefficient (vertices children marks : Nat) (degrees : Fin children → Fin (vertices-1+1)) : Nat :=
  if vertices=0 then 0 else towerNamedCoefficient (vertices-1) marks children false (fun child => (degrees child,false)) 0

theorem tower_root_level_coefficient_eq vertices children marks degrees :
    towerRootLevelCoefficient vertices children marks degrees=recursiveRootCoefficient vertices children marks degrees := by
  simp only [towerRootLevelCoefficient,recursiveRootCoefficient,tower_named_coefficient_eq]

end ReducibleFlow.Statement
