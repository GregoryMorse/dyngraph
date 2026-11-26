module
public import PopulationKernelModels
public import CompactTowerLevel

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

/-- Both positive/zero source cohorts use the same weighted population
kernel. Their full class counts and independent shot increments are joined
only after both rows have been observed. -/
def populationPlainClassMass (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (observe : (Bool → Nat) → Nat → Int) : Int :=
  populationKernel (populations false) (layerNumericPlainCellCoefficient targets false eligible)
    (fun first => populationKernel (populations true) (layerNumericPlainCellCoefficient targets true eligible)
      (fun second =>
        let counts : Bool → (Bool×Bool) → Nat := fun old => Bool.rec first second old
        observe (fun positive => counts false (positive,false)+counts false (positive,true)+
          counts true (positive,false)+counts true (positive,true))
          (counts false (false,true)+counts false (true,true)+counts true (false,true)+counts true (true,true))))

/-- Fresh incoming classes use that same kernel, with unit cell weights;
all signed picker states and direct/return coordinates remain explicit. -/
def populationIncomingMass {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (observe : LayerPlainRegimeSummary → Int) : Int :=
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  populationKernel fresh (fun _ : Bool×Bool => 1) (fun counts =>
    scalarPacketTransition (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
      (layerConePickerKindCount .late kinds) pickedReturn counts observe)

/-- Every degree/shot class uses the identical multinomial kernel. The
cell alphabet keeps each attainable added degree and optional return bit;
the observation retains the exact class list and total shot increment. -/
def populationRefinedClassMass (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) (observe : LayerRefinedProductionClassKey → Int) : Int :=
  classes.foldr (fun entry prior observe =>
    populationKernel entry.snd
      (fun cell : LayerRefinedProductionDegreeCell targets entry.fst.snd eligible => targets.choose cell.val.fst.val)
      (fun counts =>
        let cells := (layerRefinedProductionDegreeCellListing targets entry.fst.snd eligible).elements
        prior (fun tail => observe (layerRefinedProductionJoinClassKeys
          (cells.map (fun cell => (layerRefinedProductionDegreeCellClass entry.fst.fst entry.fst.snd cell,counts cell)),
            (cells.map (fun cell => bitValue cell.val.snd*counts cell)).sum) tail))))
    (fun observe => observe ([],0)) observe

/-- Join previous and older physical cohorts pointwise, keeping their
return increments separate until the original output shift is applied. -/
def populationVectorClassStep {C : Type u} (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  populationPlainClassMass (fun positive => if positive then 0 else cache.previousPhysical)
    summary.previousTargets summary.previousReturn (fun previous previousShot =>
      populationPlainClassMass cache.olderPhysical summary.olderTargets summary.olderReturn (fun older olderShot =>
        layerPlainProductionShiftLookup (summary.direct,previousShot+olderShot,summary.returnDirect != 0) key
          (lookup (layerPlainProductionCacheNext cache chosen fresh (fun flag => previous flag+older flag) pickedReturn))))

/-- Both exact class canonicalizations and the child-cap domain are
unchanged; only their two arithmetic population loops are shared. -/
def populationFixedRefinedClassMass {C : Type u} (cones : FiniteListing C) (width : Nat)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (observe : LayerRefinedProductionClassKey → Int) : Int :=
  let oldCap := width-layerRefinedProductionCacheRemaining cones cache
  let jointCap := oldCap+max summary.previousTargets summary.olderTargets
  let childCap := layerRefinedProductionFixedChildCap cones width cache chosen fresh pickedReturn
  populationRefinedClassMass summary.previousTargets summary.previousReturn
    (layerRefinedProductionPreviousClasses cache.previousPhysical) (fun previous =>
      populationRefinedClassMass summary.olderTargets summary.olderReturn cache.olderPhysical (fun older =>
        observe (layerRefinedProductionCanonicalClassKey childCap
          (layerRefinedProductionCanonicalClassKey jointCap (layerRefinedProductionJoinClassKeys previous older)))))

end ReducibleFlow.Statement
