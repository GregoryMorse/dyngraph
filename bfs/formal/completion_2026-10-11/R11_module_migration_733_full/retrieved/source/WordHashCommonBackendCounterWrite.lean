module
public import WordHashCommonBackendCounterOps

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCounterWrite
open WordHashCommonBackendControlState (Counter State Rep value)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonROMLayout (layout budget)

def reference {dataWidth : Nat} (counter : Counter) (target : WordHashCallerIR.Location)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  {physical with core:=WordHashPhysicalCaller.write target (value physical counter) physical.core}

def profile (dataWidth : Nat) (counter : Counter) (target : WordHashCallerIR.Location)
    (state : State dataWidth) : State dataWidth×Nat :=
  let loaded:=WordHashCommonBackendCounterOps.load dataWidth counter state
  let written:=WordHashCommonBackendMachine.execute
    (WordHashCommonBackendActions.writeRegister dataWidth target) loaded.1.bank.bank.backend
  ({loaded.1 with bank:={loaded.1.bank with bank:={loaded.1.bank.bank with backend:=written.1}}},loaded.2+written.2)

theorem profile_refines (dataWidth : Nat) (counter : Counter) (target : WordHashCallerIR.Location)
    (state : State dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    Rep (profile dataWidth counter target state).1 (reference counter target physical) ∧
    Cache dataWidth (profile dataWidth counter target state).1.bank.bank.backend ∧
    (profile dataWidth counter target state).2≤6 := by
  have hl:=WordHashCommonBackendCounterOps.load_refines dataWidth counter state physical h cache
  obtain ⟨address,oldValue,hr⟩:=h.1
  have hv : WordHashCommonBackendRepresentation.Rep dataWidth
      (WordHashCommonBackendCounterOps.load dataWidth counter state).1.bank.bank.backend
      ⟨physical.core,address,value physical counter⟩ := by
    change WordHashCommonBackendRepresentation.Rep dataWidth
      (WordHashCommonBackendMachine.put state.bank.bank.backend .value (state.counters counter)) _
    rw [h.2 counter]
    exact WordHashCommonBackendWrites.put_rep state.bank.bank.backend ⟨physical.core,address,oldValue⟩ hr .value _
  have hw:=WordHashCommonBackendAtomic.write_register_refines dataWidth target
    (WordHashCommonBackendCounterOps.load dataWidth counter state).1.bank.bank.backend
    ⟨physical.core,address,value physical counter⟩ hv hl.2
  refine ⟨⟨WordHashCommonBackendCore.full_core dataWidth _ _ hw.1,?_⟩,hw.2,?_⟩
  · intro other
    cases other <;> exact h.2 _
  · have hc:=WordHashCommonBackendActions.write_register_count dataWidth target
      (WordHashCommonBackendCounterOps.load dataWidth counter state).1.bank.bank.backend
    change 1+(WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.writeRegister dataWidth target)
      (WordHashCommonBackendCounterOps.load dataWidth counter state).1.bank.bank.backend).2≤6
    omega

theorem profile_counters (dataWidth : Nat) (counter : Counter) (target : WordHashCallerIR.Location)
    (state : State dataWidth) : (profile dataWidth counter target state).1.counters=state.counters := rfl

theorem profile_preserves (dataWidth : Nat) (counter : Counter) (target : WordHashCallerIR.Location)
    (state : State dataWidth) :
    (profile dataWidth counter target state).1.bank.depth=state.bank.depth ∧
    (profile dataWidth counter target state).1.bank.bank.incoming=state.bank.bank.incoming ∧
    (profile dataWidth counter target state).1.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  have hl:=WordHashCommonBackendCounterOps.load_preserves dataWidth counter state
  have hw:=WordHashCommonBackendExtraFrame.execute_preserves dataWidth .address _
    (WordHashCommonBackendExtraFrame.write_preserves_address dataWidth target)
    (WordHashCommonBackendCounterOps.load dataWidth counter state).1.bank.bank.backend
  exact ⟨rfl,rfl,hw.trans hl.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCounterWrite
