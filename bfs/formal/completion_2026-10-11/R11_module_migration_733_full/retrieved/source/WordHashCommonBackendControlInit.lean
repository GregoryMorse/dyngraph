module
public import WordHashCommonBackendControlState
public import WordHashCommonBackendExtraFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendControlInit
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendControlState (Counter State counters Rep)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)

def location : Counter→WordHashCallerIR.Location
  | .oldHead => .frame .current .head
  | .oldCount => .frame .current .count
  | .newHead => .frame .current .otherHead
  | .newCount => .frame .current .otherCount

def instruction (dataWidth : Nat) (target : Counter) (state : State dataWidth) : State dataWidth×Nat :=
  let loaded:=WordHashCommonBackendMachine.execute
    (WordHashCommonBackendActions.source dataWidth (.register (location target))) state.bank.bank.backend
  let staged : State dataWidth:={state with bank:={state.bank with bank:={state.bank.bank with backend:=loaded.1}}}
  let result:=WordHashCommonBackendControlState.capture dataWidth .value target staged
  (result.1,loaded.2+result.2)

theorem instruction_refines (dataWidth : Nat) (target : Counter) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.bank.bank.backend physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    CoreRep dataWidth (instruction dataWidth target state).1.bank.bank.backend physical ∧
    Cache dataWidth (instruction dataWidth target state).1.bank.bank.backend ∧
    (∀ counter,(instruction dataWidth target state).1.counters counter=
      if counter=target then WordHashCommonRAM.data (layout dataWidth budget) (physical.store.registers (location target))
      else state.counters counter) ∧ (instruction dataWidth target state).2≤6 := by
  obtain ⟨address,value,hr⟩:=h
  have hp:=WordHashCommonBackendAtomic.source_refines dataWidth (.register (location target)) state.bank.bank.backend
    ⟨physical,address,value⟩ hr cache
  have hv : (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendActions.source dataWidth (.register (location target))) state.bank.bank.backend).1.extra .value=
      WordHashCommonRAM.data (layout dataWidth budget) (physical.store.registers (location target)) := hp.1.fields .value
  refine ⟨WordHashCommonBackendCore.full_core dataWidth _ _ hp.1,hp.2,?_,?_⟩
  · intro counter
    change (if counter=target then _ else _)=_
    rw [hv]
  · have hc:=WordHashCommonBackendAtomic.source_count dataWidth (.register (location target)) state.bank.bank.backend
    change (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendActions.source dataWidth (.register (location target))) state.bank.bank.backend).2+1≤6
    omega

theorem instruction_preserves (dataWidth : Nat) (target : Counter) (state : State dataWidth) :
    (instruction dataWidth target state).1.bank.depth=state.bank.depth ∧
    (instruction dataWidth target state).1.bank.bank.incoming=state.bank.bank.incoming ∧
    (instruction dataWidth target state).1.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  refine ⟨rfl,rfl,?_⟩
  exact WordHashCommonBackendExtraFrame.execute_preserves dataWidth .address _
    (WordHashCommonBackendExtraFrame.source_preserves_address dataWidth (.register (location target))) state.bank.bank.backend

attribute [local irreducible] instruction

def profile (dataWidth : Nat) : List Counter→State dataWidth→State dataWidth×Nat
  | [],state => (state,0)
  | target::rest,state =>
    let first:=instruction dataWidth target state
    let tail:=profile dataWidth rest first.1
    (tail.1,first.2+tail.2)

theorem profile_refines (dataWidth : Nat) (code : List Counter) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.bank.bank.backend physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    CoreRep dataWidth (profile dataWidth code state).1.bank.bank.backend physical ∧
    Cache dataWidth (profile dataWidth code state).1.bank.bank.backend ∧
    (∀ counter,(profile dataWidth code state).1.counters counter=
      if counter∈code then WordHashCommonRAM.data (layout dataWidth budget) (physical.store.registers (location counter))
      else state.counters counter) ∧ (profile dataWidth code state).2≤6*code.length := by
  induction code generalizing state with
  | nil =>
    refine ⟨h,cache,?_,Nat.le_refl 0⟩
    intro counter
    simp only [profile,List.not_mem_nil,ite_false]
  | cons first rest ih =>
    have hp:=instruction_refines dataWidth first state physical h cache
    have ht:=ih (instruction dataWidth first state).1 hp.1 hp.2.1
    refine ⟨ht.1,ht.2.1,?_,?_⟩
    · intro counter
      change (profile dataWidth rest (instruction dataWidth first state).1).1.counters counter=_
      rw [ht.2.2.1 counter,hp.2.2.1 counter]
      by_cases same : counter=first
      · subst counter
        simp only [List.mem_cons,eq_self,true_or,ite_true]
        split <;> rfl
      · by_cases member : counter∈rest <;> simp only [List.mem_cons,same,member,false_or,ite_true,ite_false]
    · have hc:=hp.2.2.2
      have hr:=ht.2.2.2
      change (instruction dataWidth first state).2+(profile dataWidth rest (instruction dataWidth first state).1).2≤6*(rest.length+1)
      omega

theorem profile_preserves (dataWidth : Nat) (code : List Counter) (state : State dataWidth) :
    (profile dataWidth code state).1.bank.depth=state.bank.depth ∧
    (profile dataWidth code state).1.bank.bank.incoming=state.bank.bank.incoming ∧
    (profile dataWidth code state).1.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  induction code generalizing state with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons first rest ih =>
    have hp:=instruction_preserves dataWidth first state
    have ht:=ih (instruction dataWidth first state).1
    exact ⟨ht.1.trans hp.1,ht.2.1.trans hp.2.1,ht.2.2.trans hp.2.2⟩

def frame {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) : WordHashFlatControl.Frame dataWidth :=
  WordHashCallerLayout.frameView physical.store.registers .current

theorem control_fields {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) (counter : Counter) :
    WordHashCommonBackendControlState.value (WordHashPhysicalCore.control (frame physical) physical) counter=
      physical.store.registers (location counter) := by
  cases counter <;> rfl

def boot (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat := profile dataWidth counters state

theorem initialize_refines (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.bank.bank.backend physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    Rep (boot dataWidth state).1 (WordHashPhysicalCore.control (frame physical) physical) ∧
    Cache dataWidth (boot dataWidth state).1.bank.bank.backend ∧ (boot dataWidth state).2≤24 := by
  have hp:=profile_refines dataWidth counters state physical h cache
  refine ⟨⟨hp.1,?_⟩,hp.2.1,?_⟩
  · intro counter
    have hs : (boot dataWidth state).1.counters counter=
        WordHashCommonRAM.data (layout dataWidth budget) (physical.store.registers (location counter)) := by
      simpa only [boot,ite_eq_left (WordHashCommonBackendControlState.counters_complete counter)] using hp.2.2.1 counter
    exact hs.trans (congrArg (WordHashCommonRAM.data (layout dataWidth budget)) (control_fields physical counter).symm)
  · simpa only [boot,WordHashCommonBackendControlState.counters_length] using hp.2.2.2

theorem initialize_preserves (dataWidth : Nat) (state : State dataWidth) :
    (boot dataWidth state).1.bank.depth=state.bank.depth ∧
    (boot dataWidth state).1.bank.bank.incoming=state.bank.bank.incoming ∧
    (boot dataWidth state).1.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address :=
  profile_preserves dataWidth counters state

end DynamicLexBFS.WordHashCommonBackendControlInit
