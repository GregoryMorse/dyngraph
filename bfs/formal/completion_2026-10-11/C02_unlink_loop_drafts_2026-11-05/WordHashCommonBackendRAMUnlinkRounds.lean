module
public import WordHashCommonBackendRAMUnwindCycle
public import WordHashCommonBackendRAMControlLift

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMUnlinkRounds
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live Ready fuel)

attribute [local irreducible] Ready fuel
  WordHashCommonBackendRAMUnlinkDescentCycle.run WordHashCommonBackendRAMUnlinkDescentCycle.profile
  WordHashCommonBackendRAMUnwindCycle.run WordHashCommonBackendRAMUnwindCycle.profile
  WordHashCommonBackendCPUUnlinkDescentStep.run WordHashCommonBackendCPUUnlinkDescentStep.profile
  WordHashCommonBackendCPUUnwindStep.run WordHashCommonBackendCPUUnwindStep.profile

theorem descent_ready (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    Ready dataWidth (WordHashCommonBackendRAMUnlinkDescentCycle.run dataWidth base state.val).1 := by
  exact WordHashCommonBackendRAMControlLift.ready_transfer (Ready dataWidth) _ _ _
    (WordHashCommonBackendRAMUnlinkDescentCycle.run_eq dataWidth base state)
    (WordHashCommonBackendCPUUnlinkDescentStep.run dataWidth base state).1.property

def descentStep (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth×Bool :=
  WordHashCommonBackendRAMControlLift.pack (Ready dataWidth)
    (WordHashCommonBackendRAMUnlinkDescentCycle.run dataWidth base state.val) (descent_ready dataWidth base state)

attribute [local irreducible] descentStep

def descentCharged (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : (Live dataWidth×Bool)×Nat :=
  let moved:=descentStep dataWidth base state
  (moved,(WordHashCommonBackendRAMUnlinkDescentCycle.profile dataWidth base state.val).2+
    (if moved.2 then 0 else 1))

theorem descent_step_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    descentStep dataWidth base state=WordHashCommonBackendCPUUnlinkDescentStep.run dataWidth base state := by
  simpa only [descentStep] using WordHashCommonBackendRAMControlLift.pack_eq (Ready dataWidth)
    (WordHashCommonBackendRAMUnlinkDescentCycle.run dataWidth base state.val) (descent_ready dataWidth base state)
    (WordHashCommonBackendCPUUnlinkDescentStep.run dataWidth base state)
    (WordHashCommonBackendRAMUnlinkDescentCycle.run_eq dataWidth base state)

theorem descent_decreases (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (continuing : ¬(descentCharged dataWidth base state).1.2=true) :
    fuel dataWidth (descentCharged dataWidth base state).1.1.val<fuel dataWidth state.val := by
  change ¬(descentStep dataWidth base state).2=true at continuing
  change fuel dataWidth (descentStep dataWidth base state).1.val<fuel dataWidth state.val
  rw [descent_step_eq] at continuing ⊢
  exact WordHashCommonBackendCPUUnlinkDescentStep.decreases dataWidth base state continuing

theorem descent_same (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (descentCharged dataWidth base state).1=(WordHashCommonBackendCPUUnlinkDescentStep.profile dataWidth base state).1 := by
  exact (descent_step_eq dataWidth base state).trans
    (WordHashCommonBackendCPUUnlinkDescentStep.erasure dataWidth base state).symm

theorem descent_bound (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (descentCharged dataWidth base state).2≤2*(WordHashCommonBackendCPUUnlinkDescentStep.profile dataWidth base state).2 := by
  have positive:=WordHashCommonBackendRAMUnlinkDescentCycle.positive dataWidth base state.val
  have cost:=WordHashCommonBackendRAMUnlinkDescentCycle.cost_eq dataWidth base state
  have edge : (if (descentStep dataWidth base state).2 then 0 else 1)≤1 := by split <;> decide
  change (WordHashCommonBackendRAMUnlinkDescentCycle.profile dataWidth base state.val).2+_≤_
  omega

theorem unwind_ready (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPUUnwindDomain.Live dataWidth) :
    Ready dataWidth (WordHashCommonBackendRAMUnwindCycle.run dataWidth base state.val.val).1 := by
  exact WordHashCommonBackendRAMControlLift.ready_transfer (Ready dataWidth) _ _ _
    (WordHashCommonBackendRAMUnwindCycle.run_eq dataWidth base state)
    (WordHashCommonBackendCPUUnwindStep.run dataWidth base state).1.val.property

theorem unwind_domain (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPUUnwindDomain.Live dataWidth) :
    WordHashCommonBackendCPUUnwindDomain.Domain dataWidth
      ⟨(WordHashCommonBackendRAMUnwindCycle.run dataWidth base state.val.val).1,unwind_ready dataWidth base state⟩ := by
  exact WordHashCommonBackendRAMControlLift.domain_transfer (Ready dataWidth)
    (WordHashCommonBackendCPUUnwindDomain.Domain dataWidth) _ _ _
    (WordHashCommonBackendRAMUnwindCycle.run_eq dataWidth base state) (unwind_ready dataWidth base state)
    (WordHashCommonBackendCPUUnwindStep.run dataWidth base state).1.property

def unwindStep (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPUUnwindDomain.Live dataWidth) :
    WordHashCommonBackendCPUUnwindDomain.Live dataWidth×Bool :=
  WordHashCommonBackendRAMControlLift.nested (Ready dataWidth) (WordHashCommonBackendCPUUnwindDomain.Domain dataWidth)
    (WordHashCommonBackendRAMUnwindCycle.run dataWidth base state.val.val)
    (unwind_ready dataWidth base state) (unwind_domain dataWidth base state)

attribute [local irreducible] unwindStep

def unwindCharged (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPUUnwindDomain.Live dataWidth) :
    (WordHashCommonBackendCPUUnwindDomain.Live dataWidth×Bool)×Nat :=
  let moved:=unwindStep dataWidth base state
  (moved,(WordHashCommonBackendRAMUnwindCycle.profile dataWidth base state.val.val).2+
    (if moved.2 then 0 else 1))

theorem unwind_step_eq (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPUUnwindDomain.Live dataWidth) :
    unwindStep dataWidth base state=WordHashCommonBackendCPUUnwindStep.run dataWidth base state := by
  simpa only [unwindStep] using WordHashCommonBackendRAMControlLift.nested_eq (Ready dataWidth)
    (WordHashCommonBackendCPUUnwindDomain.Domain dataWidth)
    (WordHashCommonBackendRAMUnwindCycle.run dataWidth base state.val.val)
    (unwind_ready dataWidth base state) (unwind_domain dataWidth base state)
    (WordHashCommonBackendCPUUnwindStep.run dataWidth base state)
    (WordHashCommonBackendRAMUnwindCycle.run_eq dataWidth base state)

theorem unwind_decreases (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPUUnwindDomain.Live dataWidth)
    (continuing : ¬(unwindCharged dataWidth base state).1.2=true) :
    WordHashCommonBackendCPUUnwindDomain.measure dataWidth (unwindCharged dataWidth base state).1.1<
      WordHashCommonBackendCPUUnwindDomain.measure dataWidth state := by
  change ¬(unwindStep dataWidth base state).2=true at continuing
  change WordHashCommonBackendCPUUnwindDomain.measure dataWidth (unwindStep dataWidth base state).1<_
  rw [unwind_step_eq] at continuing ⊢
  exact WordHashCommonBackendCPUUnwindStep.decreases dataWidth base state continuing

theorem unwind_same (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPUUnwindDomain.Live dataWidth) :
    (unwindCharged dataWidth base state).1=(WordHashCommonBackendCPUUnwindStep.profile dataWidth base state).1 := by
  exact (unwind_step_eq dataWidth base state).trans (WordHashCommonBackendCPUUnwindStep.erasure dataWidth base state).symm

theorem unwind_bound (dataWidth : Nat) (base : Word dataWidth) (state : WordHashCommonBackendCPUUnwindDomain.Live dataWidth) :
    (unwindCharged dataWidth base state).2≤2*(WordHashCommonBackendCPUUnwindStep.profile dataWidth base state).2 := by
  have positive:=WordHashCommonBackendRAMUnwindCycle.positive dataWidth base state.val.val
  have cost:=WordHashCommonBackendRAMUnwindCycle.cost_eq dataWidth base state
  have edge : (if (unwindStep dataWidth base state).2 then 0 else 1)≤1 := by split <;> decide
  change (WordHashCommonBackendRAMUnwindCycle.profile dataWidth base state.val.val).2+_≤_
  omega

end DynamicLexBFS.WordHashCommonBackendRAMUnlinkRounds
