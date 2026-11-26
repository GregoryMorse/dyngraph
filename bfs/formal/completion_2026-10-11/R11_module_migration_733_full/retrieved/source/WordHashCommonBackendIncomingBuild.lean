module
public import WordHashCommonBackendExtraFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendIncomingBuild
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendIngress (State sources InputRep)
open WordHashCallerIngress (Source Input)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)

def location : Source→WordHashCallerIR.Location
  | .frame field => .frame .current field
  | .packet field => .packet false field
  | .argument field => .argument field

def input {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) : Input dataWidth :=
  ⟨physical.store.registers (.argument .live),WordHashCallerLayout.frameView physical.store.registers .current,
   physical.store.heap,WordHashCallerLayout.packetView physical.store.registers false,
   physical.store.registers (.argument .start),physical.store.registers (.argument .capacity),
   physical.store.registers (.argument .initialized)⟩

theorem read_input {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) (source : Source) :
    WordHashCallerIngress.read (input physical) source=physical.store.registers (location source) := by
  cases source with
  | frame field => cases field <;> rfl
  | packet field => cases field <;> rfl
  | argument field => cases field <;> rfl

def instruction (dataWidth : Nat) (source : Source) (state : State dataWidth) : State dataWidth × Nat :=
  let loaded:=WordHashCommonBackendMachine.execute
    (WordHashCommonBackendActions.source dataWidth (.register (location source))) state.backend
  ({backend:=loaded.1,incoming:=fun other=>if other=source then loaded.1.extra .value else state.incoming other},loaded.2+1)

theorem instruction_refines (dataWidth : Nat) (source : Source) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.backend physical)
    (cache : Cache dataWidth state.backend) :
    CoreRep dataWidth (instruction dataWidth source state).1.backend physical ∧
    Cache dataWidth (instruction dataWidth source state).1.backend ∧
    (∀ other,(instruction dataWidth source state).1.incoming other=
      if other=source then WordHashCommonRAM.data (layout dataWidth budget) (physical.store.registers (location source))
      else state.incoming other) ∧ (instruction dataWidth source state).2≤6 := by
  obtain ⟨address,value,hr⟩:=h
  have hp:=WordHashCommonBackendAtomic.source_refines dataWidth (.register (location source)) state.backend
    ⟨physical,address,value⟩ hr cache
  have hv : (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendActions.source dataWidth (.register (location source))) state.backend).1.extra .value=
      WordHashCommonRAM.data (layout dataWidth budget) (physical.store.registers (location source)) := hp.1.fields .value
  refine ⟨WordHashCommonBackendCore.full_core dataWidth _ _ hp.1,hp.2,?_,?_⟩
  · intro other
    change (if other=source then _ else _)=_
    rw [hv]
  · have hc:=WordHashCommonBackendAtomic.source_count dataWidth (.register (location source)) state.backend
    change (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendActions.source dataWidth (.register (location source))) state.backend).2+1≤6
    omega

theorem instruction_address (dataWidth : Nat) (source : Source) (state : State dataWidth) :
    (instruction dataWidth source state).1.backend.extra .address=state.backend.extra .address :=
  WordHashCommonBackendExtraFrame.execute_preserves dataWidth .address _
    (WordHashCommonBackendExtraFrame.source_preserves_address dataWidth (.register (location source))) state.backend

def profile (dataWidth : Nat) : List Source→State dataWidth→State dataWidth × Nat
  | [],state => (state,0)
  | source::rest,state =>
    let first:=instruction dataWidth source state
    let tail:=profile dataWidth rest first.1
    (tail.1,first.2+tail.2)

theorem profile_refines (dataWidth : Nat) (code : List Source) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.backend physical)
    (cache : Cache dataWidth state.backend) :
    CoreRep dataWidth (profile dataWidth code state).1.backend physical ∧
    Cache dataWidth (profile dataWidth code state).1.backend ∧
    (∀ source,(profile dataWidth code state).1.incoming source=
      if source∈code then WordHashCommonRAM.data (layout dataWidth budget) (physical.store.registers (location source))
      else state.incoming source) ∧ (profile dataWidth code state).2≤6*code.length := by
  induction code generalizing state with
  | nil =>
    refine ⟨h,cache,?_,Nat.le_refl 0⟩
    intro source
    simp only [profile,List.not_mem_nil,ite_false]
  | cons first rest ih =>
    have hp:=instruction_refines dataWidth first state physical h cache
    have ht:=ih (instruction dataWidth first state).1 hp.1 hp.2.1
    refine ⟨ht.1,ht.2.1,?_,?_⟩
    · intro source
      change (profile dataWidth rest (instruction dataWidth first state).1).1.incoming source=_
      rw [ht.2.2.1 source,hp.2.2.1 source]
      by_cases same : source=first
      · subst source
        simp only [List.mem_cons,eq_self,true_or,ite_true]
        split <;> rfl
      · by_cases member : source∈rest <;> simp only [List.mem_cons,same,member,false_or,ite_true,ite_false]
    · have hc:=hp.2.2.2
      have hr:=ht.2.2.2
      change (instruction dataWidth first state).2+(profile dataWidth rest (instruction dataWidth first state).1).2≤6*(rest.length+1)
      omega

theorem profile_address (dataWidth : Nat) (code : List Source) (state : State dataWidth) :
    (profile dataWidth code state).1.backend.extra .address=state.backend.extra .address := by
  induction code generalizing state with
  | nil => rfl
  | cons first rest ih =>
    exact (ih (instruction dataWidth first state).1).trans (instruction_address dataWidth first state)

theorem initialized_refines (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.backend physical)
    (cache : Cache dataWidth state.backend) :
    CoreRep dataWidth (profile dataWidth sources state).1.backend physical ∧
    Cache dataWidth (profile dataWidth sources state).1.backend ∧
    InputRep (profile dataWidth sources state).1 (input physical) ∧ (profile dataWidth sources state).2≤174 := by
  have hp:=profile_refines dataWidth sources state physical h cache
  refine ⟨hp.1,hp.2.1,?_,?_⟩
  · intro source
    have hs : (profile dataWidth sources state).1.incoming source=
        WordHashCommonRAM.data (layout dataWidth budget) (physical.store.registers (location source)) := by
      simpa only [ite_eq_left (WordHashCommonBackendIngress.sources_complete source)] using hp.2.2.1 source
    exact hs.trans (congrArg (WordHashCommonRAM.data (layout dataWidth budget)) (read_input physical source).symm)
  · simpa only [WordHashCommonBackendIngress.sources_length] using hp.2.2.2

def build (dataWidth : Nat) (state : State dataWidth) (ready : WordHashCommonBackendCore.Ready dataWidth state.backend) :
    WordHashCommonBackendBankState.Live dataWidth × Nat :=
  let result:=profile dataWidth sources state
  let valid : WordHashCommonBackendBankState.Ready dataWidth result.1 := by
    obtain ⟨cache,physical,h⟩:=ready
    have hp:=initialized_refines dataWidth state physical h cache
    exact ⟨hp.2.1,physical,input physical,hp.1,hp.2.2.1⟩
  (⟨result.1,valid⟩,result.2)

theorem build_refines (dataWidth : Nat) (state : State dataWidth) (ready : WordHashCommonBackendCore.Ready dataWidth state.backend)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.backend physical)
    (cache : Cache dataWidth state.backend) :
    CoreRep dataWidth (build dataWidth state ready).1.val.backend physical ∧
    InputRep (build dataWidth state ready).1.val (input physical) ∧ (build dataWidth state ready).2≤174 := by
  have hp:=initialized_refines dataWidth state physical h cache
  exact ⟨hp.1,hp.2.2.1,hp.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendIncomingBuild
