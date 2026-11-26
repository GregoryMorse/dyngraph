module
public import WordHashCommonBackendControlInit

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCounterOps
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendControlState (Counter State CPURegister read readExisting sourceRegister Rep value)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)

def putCounter {dataWidth : Nat} (physical : WordHashPhysicalControl.State dataWidth)
    (target : Counter) (word : Word dataWidth) : WordHashPhysicalControl.State dataWidth :=
  match target with
  | .oldHead => {physical with oldHead:=word}
  | .oldCount => {physical with oldCount:=word}
  | .newHead => {physical with newHead:=word}
  | .newCount => {physical with newCount:=word}

theorem putCounter_core {dataWidth : Nat} (physical : WordHashPhysicalControl.State dataWidth)
    (target : Counter) (word : Word dataWidth) : (putCounter physical target word).core=physical.core := by
  cases target <;> rfl

theorem putCounter_value {dataWidth : Nat} (physical : WordHashPhysicalControl.State dataWidth)
    (target other : Counter) (word : Word dataWidth) :
    value (putCounter physical target word) other=if other=target then word else value physical other := by
  cases target <;> cases other <;> rfl

-- One common-word CPU move from a represented counter to the value register.
def load (dataWidth : Nat) (counter : Counter) (state : State dataWidth) : State dataWidth×Nat :=
  ({state with bank:={state.bank with bank:={state.bank.bank with
    backend:=WordHashCommonBackendMachine.put state.bank.bank.backend .value (state.counters counter)}}},1)

theorem load_count (dataWidth : Nat) (counter : Counter) (state : State dataWidth) :
    (load dataWidth counter state).2=1 := rfl

theorem load_value (dataWidth : Nat) (counter : Counter) (state : State dataWidth) :
    (load dataWidth counter state).1.bank.bank.backend.extra .value=state.counters counter :=
  WordHashCommonBackendMachine.put_same state.bank.bank.backend .value _

theorem load_read (dataWidth : Nat) (counter : Counter) (state : State dataWidth) (register : CPURegister) :
    read (load dataWidth counter state).1 register=
      if register=sourceRegister .value then read state (.counter counter) else read state register := by
  cases register with
  | counter other => rfl
  | existing register =>
    cases register with
    | depth => rfl
    | existing register =>
      cases register with
      | incoming source => rfl
      | existing register =>
        cases register with
        | extra field => simp [WordHashCommonBackendControlState.read,WordHashCommonBackendControlState.readExisting,
            WordHashCommonBackendControlState.sourceRegister,load,WordHashCommonBackendMachine.put]
        | existing register => cases register <;> rfl

theorem load_refines (dataWidth : Nat) (counter : Counter) (state : State dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    Rep (load dataWidth counter state).1 physical ∧
    Cache dataWidth (load dataWidth counter state).1.bank.bank.backend := by
  obtain ⟨address,oldValue,hr⟩:=h.1
  have hp:=WordHashCommonBackendWrites.put_rep state.bank.bank.backend ⟨physical.core,address,oldValue⟩ hr .value (value physical counter)
  refine ⟨⟨?_,h.2⟩,?_⟩
  · change CoreRep dataWidth (WordHashCommonBackendMachine.put state.bank.bank.backend .value (state.counters counter)) physical.core
    rw [h.2 counter]
    exact WordHashCommonBackendCore.full_core dataWidth _ _ hp
  · exact WordHashCommonBackendWrites.cache_memory state.bank.bank.backend _ cache rfl rfl rfl

theorem load_preserves (dataWidth : Nat) (counter : Counter) (state : State dataWidth) :
    (load dataWidth counter state).1.bank.depth=state.bank.depth ∧
    (load dataWidth counter state).1.bank.bank.incoming=state.bank.bank.incoming ∧
    (load dataWidth counter state).1.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  refine ⟨rfl,rfl,?_⟩
  exact WordHashCommonBackendMachine.put_other state.bank.bank.backend .value .address _ (by decide)

def instruction (dataWidth : Nat) (source : WordHashCallerIR.Location) (target : Counter)
    (state : State dataWidth) : State dataWidth×Nat :=
  let loaded:=WordHashCommonBackendMachine.execute
    (WordHashCommonBackendActions.source dataWidth (.register source)) state.bank.bank.backend
  let staged : State dataWidth:={state with bank:={state.bank with bank:={state.bank.bank with backend:=loaded.1}}}
  let result:=WordHashCommonBackendControlState.capture dataWidth .value target staged
  (result.1,loaded.2+result.2)

theorem instruction_refines (dataWidth : Nat) (source : WordHashCallerIR.Location) (target : Counter)
    (state : State dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    Rep (instruction dataWidth source target state).1
      (putCounter physical target (physical.core.store.registers source)) ∧
    Cache dataWidth (instruction dataWidth source target state).1.bank.bank.backend ∧
    (instruction dataWidth source target state).2≤6 := by
  obtain ⟨address,oldValue,hr⟩:=h.1
  have hp:=WordHashCommonBackendAtomic.source_refines dataWidth (.register source) state.bank.bank.backend
    ⟨physical.core,address,oldValue⟩ hr cache
  have hv : (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendActions.source dataWidth (.register source)) state.bank.bank.backend).1.extra .value=
      WordHashCommonRAM.data (layout dataWidth budget) (physical.core.store.registers source) := hp.1.fields .value
  refine ⟨⟨?_,?_⟩,hp.2,?_⟩
  · rw [putCounter_core]
    exact WordHashCommonBackendCore.full_core dataWidth _ _ hp.1
  · intro other
    cases target <;> cases other
    all_goals first | exact hv | exact h.2 _
  · have hc:=WordHashCommonBackendAtomic.source_count dataWidth (.register source) state.bank.bank.backend
    change (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendActions.source dataWidth (.register source)) state.bank.bank.backend).2+1≤6
    omega

theorem instruction_preserves (dataWidth : Nat) (source : WordHashCallerIR.Location) (target : Counter)
    (state : State dataWidth) :
    (instruction dataWidth source target state).1.bank.depth=state.bank.depth ∧
    (instruction dataWidth source target state).1.bank.bank.incoming=state.bank.bank.incoming ∧
    (instruction dataWidth source target state).1.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  refine ⟨rfl,rfl,?_⟩
  exact WordHashCommonBackendExtraFrame.execute_preserves dataWidth .address _
    (WordHashCommonBackendExtraFrame.source_preserves_address dataWidth (.register source)) state.bank.bank.backend

end DynamicLexBFS.WordHashCommonBackendCounterOps
