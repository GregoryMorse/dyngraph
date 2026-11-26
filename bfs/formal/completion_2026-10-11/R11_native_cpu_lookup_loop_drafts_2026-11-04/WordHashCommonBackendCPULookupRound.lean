module
public import WordHashCommonBackendCPUControlLiteral

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPULookupRound
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendLookupControl (more next)

def advance (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    WordHashCommonMetadataMachine.State (layout dataWidth budget) × Nat :=
  let checked:=WordHashCommonBackendCPUGuard.profile dataWidth (.argument .initialized) 0 .equal physical
  if checked.1.2 then
    let tagged:=WordHashCommonBackendCPUControlLiteral.write dataWidth .tag 0 checked.1.1
    (tagged.1,checked.2+tagged.2)
  else
    let active:=WordHashCommonBackendCPUGuard.profile dataWidth (.packet false .control) 6 .less checked.1.1
    if active.1.2 then
      let moved:=WordHashCommonBackendCPUTarget.execute
        (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendLookupStep.program dataWidth base)) active.1.1
      let tagged:=WordHashCommonBackendCPUControlLiteral.write dataWidth .tag 1 moved.1
      (tagged.1,checked.2+active.2+moved.2+tagged.2)
    else
      let tagged:=WordHashCommonBackendCPUControlLiteral.write dataWidth .tag 0 active.1.1
      (tagged.1,checked.2+active.2+tagged.2)

def afterAdvance (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) : WordHashCommonBackendOwnedCaller.State dataWidth :=
  let checked:=WordHashCommonBackendCPUGuard.profile dataWidth (.argument .initialized) 0 .equal physical
  let checkedView:=WordHashCommonBackendCPUGuard.after dataWidth (.argument .initialized) 0 .equal logical
  if checked.1.2 then WordHashCommonBackendCPUControlLiteral.afterWrite dataWidth .tag 0 checkedView
  else
    let active:=WordHashCommonBackendCPUGuard.profile dataWidth (.packet false .control) 6 .less checked.1.1
    let activeView:=WordHashCommonBackendCPUGuard.after dataWidth (.packet false .control) 6 .less checkedView
    if active.1.2 then WordHashCommonBackendCPUControlLiteral.afterWrite dataWidth .tag 1
      (WordHashCommonBackendCPULookupStep.after dataWidth base active.1.1 activeView)
    else WordHashCommonBackendCPUControlLiteral.afterWrite dataWidth .tag 0 activeView

def profile (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (WordHashCommonMetadataMachine.State (layout dataWidth budget) × Bool) × Nat :=
  let moved:=advance dataWidth base physical
  let checked:=WordHashCommonBackendCPUControlLiteral.test dataWidth moved.1
  (checked.1,moved.2+checked.2)

def after (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  WordHashCommonBackendCPUControlLiteral.afterWrite dataWidth .next 0 (afterAdvance dataWidth base physical logical)

def fuel (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) : Nat :=
  (physical.core.memory (WordHashCommonLayout.registerAddress (layout dataWidth budget) (.argument .initialized))).val

def Ready (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) : Prop :=
  ∃ logical reference, Rep dataWidth physical.core.memory logical ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference ∧ Cache dataWidth (backend dataWidth logical)

abbrev Live (dataWidth : Nat) := {physical : WordHashCommonMetadataMachine.State (layout dataWidth budget) // Ready dataWidth physical}

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem advance_ready (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (advance dataWidth base physical).1.core.memory (afterAdvance dataWidth base physical logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (afterAdvance dataWidth base physical logical)) (next base reference) ∧
    Cache dataWidth (backend dataWidth (afterAdvance dataWidth base physical logical)) ∧
    (backend dataWidth (afterAdvance dataWidth base physical logical)).machine.core.registers .tag=
      word (width (layout dataWidth budget)) (if more reference then 1 else 0) ∧
    (advance dataWidth base physical).2≤WordHashCommonROMNativeCall.allowance+665 := by
  let checked:=WordHashCommonBackendCPUGuard.profile dataWidth (.argument .initialized) 0 .equal physical
  let checkedView:=WordHashCommonBackendCPUGuard.after dataWidth (.argument .initialized) 0 .equal logical
  have hf:=WordHashCommonBackendCPUGuard.ready dataWidth (.argument .initialized) 0 .equal physical logical represented reference original cache
  have flag:=WordHashCommonBackendCPUGuard.fuel_guard dataWidth physical logical represented reference original cache
  have short (a b c limit : Nat) (ha : a≤77) (hb : b≤77) (hc : c≤8) : a+b+c≤limit+665 := by omega
  have long (a b c d limit : Nat) (ha : a≤77) (hb : b≤77) (hc : c≤limit+503) (hd : d≤8) : a+b+c+d≤limit+665 := by omega
  by_cases zero : (WordHashInteriorLookup.fuel reference.store).val=0
  · have selected : checked.1.2=true := by rw [flag];simp only [zero,decide_true]
    have tagged:=WordHashCommonBackendCPUControlLiteral.write_ready dataWidth .tag 0 checked.1.1 checkedView
      hf.1 reference hf.2.1 hf.2.2.2.1
    dsimp only [checked] at selected
    have executed : advance dataWidth base physical=
        let tagged:=WordHashCommonBackendCPUControlLiteral.write dataWidth .tag 0 checked.1.1
        (tagged.1,checked.2+tagged.2) := by simp only [advance,selected,ite_true] <;> rfl
    have viewed : afterAdvance dataWidth base physical logical=
        WordHashCommonBackendCPUControlLiteral.afterWrite dataWidth .tag 0 checkedView := by
      simp only [afterAdvance,selected,ite_true] <;> rfl
    rw [executed,viewed]
    refine ⟨tagged.1,?_,tagged.2.2.1,?_,?_⟩
    · simpa only [next,more,zero,ite_true,Bool.false_eq_true,ite_false] using tagged.2.1
    · simpa only [more,zero,ite_true,Bool.false_eq_true,ite_false] using
        WordHashCommonBackendCPUControlLiteral.write_register dataWidth .tag 0 checkedView
    · have costF:=hf.2.2.2.2.2;have costT:=tagged.2.2.2
      have scalar (a b limit : Nat) (ha : a≤77) (hb : b≤8) : a+b≤limit+665 := by omega
      exact scalar _ _ _ costF costT
  · have selected : checked.1.2=false := by rw [flag];simp only [zero,decide_false]
    let active:=WordHashCommonBackendCPUGuard.profile dataWidth (.packet false .control) 6 .less checked.1.1
    let activeView:=WordHashCommonBackendCPUGuard.after dataWidth (.packet false .control) 6 .less checkedView
    have ha:=WordHashCommonBackendCPUGuard.ready dataWidth (.packet false .control) 6 .less checked.1.1 checkedView
      hf.1 reference hf.2.1 hf.2.2.2.1
    have activeFlag:=WordHashCommonBackendCPUGuard.active_guard dataWidth checked.1.1 checkedView hf.1 reference hf.2.1 hf.2.2.2.1
    by_cases running : WordHashInteriorStore.test WordHashWordLookupLoop.active reference.store=true
    · have chosen : active.1.2=true := activeFlag.trans running
      have moved:=WordHashCommonBackendCPULookupStep.ready dataWidth base active.1.1 activeView ha.1 reference ha.2.1 ha.2.2.2.1
      have tagged:=WordHashCommonBackendCPUControlLiteral.write_ready dataWidth .tag 1
        (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
          (WordHashCommonBackendLookupStep.program dataWidth base)) active.1.1).1
        (WordHashCommonBackendCPULookupStep.after dataWidth base active.1.1 activeView)
        moved.1 _ moved.2.1 moved.2.2.2.1
      dsimp only [active,checked] at chosen
      dsimp only [checked] at selected
      have executed : advance dataWidth base physical=
          let moved:=WordHashCommonBackendCPUTarget.execute
            (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendLookupStep.program dataWidth base)) active.1.1
          let tagged:=WordHashCommonBackendCPUControlLiteral.write dataWidth .tag 1 moved.1
          (tagged.1,checked.2+active.2+moved.2+tagged.2) := by
        simp only [advance,selected,Bool.false_eq_true,ite_false,chosen,ite_true] <;> rfl
      have viewed : afterAdvance dataWidth base physical logical=
          WordHashCommonBackendCPUControlLiteral.afterWrite dataWidth .tag 1
            (WordHashCommonBackendCPULookupStep.after dataWidth base active.1.1 activeView) := by
        simp only [afterAdvance,selected,Bool.false_eq_true,ite_false,chosen,ite_true] <;> rfl
      rw [executed,viewed]
      refine ⟨tagged.1,?_,tagged.2.2.1,?_,?_⟩
      · simpa only [next,more,zero,ite_false,running,ite_true] using tagged.2.1
      · simpa only [more,zero,ite_false,running,ite_true] using
          WordHashCommonBackendCPUControlLiteral.write_register dataWidth .tag 1
            (WordHashCommonBackendCPULookupStep.after dataWidth base active.1.1 activeView)
      · exact long _ _ _ _ _ hf.2.2.2.2.2 ha.2.2.2.2.2 moved.2.2.2.2 tagged.2.2.2
    · have stopped : WordHashInteriorStore.test WordHashWordLookupLoop.active reference.store=false := Bool.eq_false_iff.mpr running
      have chosen : active.1.2=false := activeFlag.trans stopped
      have tagged:=WordHashCommonBackendCPUControlLiteral.write_ready dataWidth .tag 0 active.1.1 activeView
        ha.1 reference ha.2.1 ha.2.2.2.1
      dsimp only [active,checked] at chosen
      dsimp only [checked] at selected
      have executed : advance dataWidth base physical=
          let tagged:=WordHashCommonBackendCPUControlLiteral.write dataWidth .tag 0 active.1.1
          (tagged.1,checked.2+active.2+tagged.2) := by
        simp only [advance,selected,Bool.false_eq_true,ite_false,chosen] <;> rfl
      have viewed : afterAdvance dataWidth base physical logical=
          WordHashCommonBackendCPUControlLiteral.afterWrite dataWidth .tag 0 activeView := by
        simp only [afterAdvance,selected,Bool.false_eq_true,ite_false,chosen] <;> rfl
      rw [executed,viewed]
      refine ⟨tagged.1,?_,tagged.2.2.1,?_,?_⟩
      · simpa only [next,more,zero,ite_false,stopped,Bool.false_eq_true,ite_false] using tagged.2.1
      · simpa only [more,zero,ite_false,stopped,Bool.false_eq_true,ite_false] using
          WordHashCommonBackendCPUControlLiteral.write_register dataWidth .tag 0 activeView
      · exact short _ _ _ _ hf.2.2.2.2.2 ha.2.2.2.2.2 tagged.2.2.2

theorem ready (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (profile dataWidth base physical).1.1.core.memory (after dataWidth base physical logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth base physical logical)) (next base reference) ∧
    Cache dataWidth (backend dataWidth (after dataWidth base physical logical)) ∧
    (profile dataWidth base physical).1.2= !more reference ∧
    (profile dataWidth base physical).2≤WordHashCommonROMNativeCall.allowance+678 := by
  have moved:=advance_ready dataWidth base physical logical reference represented original cache
  have tested:=WordHashCommonBackendCPUControlLiteral.test_ready dataWidth (advance dataWidth base physical).1
    (afterAdvance dataWidth base physical logical) moved.1 _ moved.2.1 moved.2.2.1
  refine ⟨tested.1,tested.2.1,tested.2.2.1,?_,?_⟩
  · change (WordHashCommonBackendCPUControlLiteral.test dataWidth (advance dataWidth base physical).1).1.2=_
    rw [tested.2.2.2.1,moved.2.2.2.1]
    exact WordHashCommonBackendLookupControl.flag_zero (layout dataWidth budget) (more reference)
  · change (advance dataWidth base physical).2+_≤_
    have scalar (a b limit : Nat) (ha : a≤limit+665) (hb : b≤13) : a+b≤limit+678 := by omega
    exact scalar _ _ _ moved.2.2.2.2 tested.2.2.2.2

theorem fuel_matches (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) :
    fuel dataWidth physical=(WordHashInteriorLookup.fuel reference.store).val := by
  have outside:=WordHashCommonBackendCPUInstructions.old_region_outside dataWidth .registers _
    (WordHashCommonLayout.register_within (layout dataWidth budget) (.argument .initialized))
  have memory:=congrArg (fun value=>value.val) (represented.outside _ outside)
  exact memory.trans (WordHashCommonBackendCore.fuel_matches dataWidth (backend dataWidth logical) reference original)

def round (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : (Live dataWidth × Bool) × Nat :=
  let checked:=profile dataWidth base state.val
  have valid : Ready dataWidth checked.1.1 := by
    obtain ⟨logical,reference,bank,core,cache⟩:=state.property
    have actual:=ready dataWidth base state.val logical reference bank core cache
    exact ⟨after dataWidth base state.val logical,next base reference,actual.1,actual.2.1,actual.2.2.1⟩
  ((⟨checked.1.1,valid⟩,checked.1.2),checked.2)

theorem round_decreases (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (continuing : ¬(round dataWidth base state).1.2=true) :
    fuel dataWidth (round dataWidth base state).1.1.val<fuel dataWidth state.val := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=ready dataWidth base state.val logical reference bank core cache
  have running : more reference=true := by
    cases choice : more reference with
    | true => rfl
    | false =>
      have stopped : (round dataWidth base state).1.2=true := actual.2.2.2.1.trans (by rw [choice];rfl)
      exact False.elim (continuing stopped)
  have nonzero:=WordHashCommonBackendLookupControl.more_nonzero reference running
  have before:=fuel_matches dataWidth state.val logical reference bank core
  have following:=fuel_matches dataWidth (profile dataWidth base state.val).1.1
    (after dataWidth base state.val logical) (next base reference) actual.1 actual.2.1
  simp only [next,running,ite_true] at following
  rw [WordHashPhysicalLoops.step_fuel,WordHashLookupPacket.word_value dataWidth _
    (by have bounded:=(WordHashInteriorLookup.fuel reference.store).isLt;omega)] at following
  change fuel dataWidth (profile dataWidth base state.val).1.1<fuel dataWidth state.val
  rw [following,before]
  exact Nat.sub_lt (Nat.pos_of_ne_zero nonzero) (by decide)

end DynamicLexBFS.WordHashCommonBackendCPULookupRound
