module
public import WordHashCommonBackendOwnedCaller
public import WordHashCommonBackendPairGuard

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedInput
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCallerIngress (Source Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep Counter)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonBackendOwnedCaller.boot

inductive Operand where
  | stored (source : Source)
  | counter (counter : Counter)
  | current (source : WordHashInteriorUnlinkCost.Source)

def meaning {dataWidth : Nat} (operand : Operand) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Word dataWidth :=
  match operand with
  | .stored source => WordHashCallerIngress.read input source
  | .counter counter => WordHashCommonBackendControlState.value physical counter
  | .current source => WordHashCommonBackendPairGuard.meaning source physical.core

def withBackend (dataWidth : Nat) (state : State dataWidth)
    (backend : WordHashCommonBackendMachine.State dataWidth) : State dataWidth :=
  (WordHashCommonBackendOwnedCaller.withIngress dataWidth state
    ({state.current.control.bank.bank with backend:=backend},0)).1

theorem with_backend_rep (dataWidth : Nat) (state : State dataWidth)
    (backend : WordHashCommonBackendMachine.State dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (hc : WordHashCommonBackendCore.CoreRep dataWidth backend physical.core) :
    Rep (withBackend dataWidth state backend).current.control physical := ⟨hc,h.2⟩

theorem with_backend_owned (dataWidth : Nat) (state : State dataWidth)
    (backend : WordHashCommonBackendMachine.State dataWidth) :
    (withBackend dataWidth state backend).owned=state.owned := rfl

def load (dataWidth : Nat) (operand : Operand) (state : State dataWidth) : State dataWidth×Nat :=
  match operand with
  | .stored source =>
    (withBackend dataWidth state (WordHashCommonBackendMachine.put state.current.control.bank.bank.backend
      .value (state.owned source)),1)
  | .counter counter =>
    (withBackend dataWidth state (WordHashCommonBackendMachine.put state.current.control.bank.bank.backend
      .value (state.current.control.counters counter)),1)
  | .current source =>
    let result:=WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.source dataWidth source)
      state.current.control.bank.bank.backend
    (withBackend dataWidth state result.1,result.2)

theorem value_load_rep (dataWidth : Nat) (state : State dataWidth) (value : Word dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    Rep (withBackend dataWidth state (WordHashCommonBackendMachine.put state.current.control.bank.bank.backend
      .value (WordHashCommonRAM.data (layout dataWidth budget) value))).current.control physical ∧
    Cache dataWidth (withBackend dataWidth state (WordHashCommonBackendMachine.put state.current.control.bank.bank.backend
      .value (WordHashCommonRAM.data (layout dataWidth budget) value))).current.control.bank.bank.backend ∧
    (WordHashCommonBackendMachine.put state.current.control.bank.bank.backend .value
      (WordHashCommonRAM.data (layout dataWidth budget) value)).extra .value=
      WordHashCommonRAM.data (layout dataWidth budget) value := by
  obtain ⟨address,oldValue,hr⟩:=h.1
  have hp:=WordHashCommonBackendWrites.put_rep state.current.control.bank.bank.backend
    ⟨physical.core,address,oldValue⟩ hr .value value
  exact ⟨with_backend_rep dataWidth state _ physical h (WordHashCommonBackendCore.full_core dataWidth _ _ hp),
    cache,WordHashCommonBackendMachine.put_same _ _ _⟩

theorem load_refines (dataWidth : Nat) (operand : Operand) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (load dataWidth operand state).1.current.control physical ∧
    Cache dataWidth (load dataWidth operand state).1.current.control.bank.bank.backend ∧
    (load dataWidth operand state).1.current.control.bank.bank.backend.extra .value=
      WordHashCommonRAM.data (layout dataWidth budget) (meaning operand input physical) ∧
    (load dataWidth operand state).2≤5 := by
  cases operand with
  | stored source =>
    simp only [load,meaning]
    rw [owned source]
    have hp:=value_load_rep dataWidth state (WordHashCallerIngress.read input source) physical h cache
    exact ⟨hp.1,hp.2.1,hp.2.2,by decide⟩
  | counter counter =>
    simp only [load,meaning]
    rw [h.2 counter]
    have hp:=value_load_rep dataWidth state (WordHashCommonBackendControlState.value physical counter) physical h cache
    exact ⟨hp.1,hp.2.1,hp.2.2,by decide⟩
  | current source =>
    obtain ⟨address,oldValue,hr⟩:=h.1
    have hp:=WordHashCommonBackendAtomic.source_refines dataWidth source state.current.control.bank.bank.backend
      ⟨physical.core,address,oldValue⟩ hr cache
    refine ⟨with_backend_rep dataWidth state _ physical h
      (WordHashCommonBackendCore.full_core dataWidth _ _ hp.1),hp.2,?_,?_⟩
    · exact hp.1.fields .value
    · exact WordHashCommonBackendAtomic.source_count dataWidth source state.current.control.bank.bank.backend

theorem load_preserves (dataWidth : Nat) (operand : Operand) (state : State dataWidth) :
    (load dataWidth operand state).1.owned=state.owned ∧
    (load dataWidth operand state).1.current.control.bank.bank.incoming=state.current.control.bank.bank.incoming := by
  cases operand <;> exact ⟨rfl,rfl⟩

def capture (dataWidth : Nat) (target : Source) (state : State dataWidth) : State dataWidth×Nat :=
  let incoming:=state.current.control.bank.bank
  WordHashCommonBackendOwnedCaller.withIngress dataWidth state
    ({incoming with incoming:=fun other=>if other=target then incoming.backend.extra .value else incoming.incoming other},1)

theorem capture_preserves (dataWidth : Nat) (target : Source) (state : State dataWidth) :
    (capture dataWidth target state).1.current.control.bank.bank.backend=state.current.control.bank.bank.backend ∧
    (capture dataWidth target state).1.current.control.counters=state.current.control.counters ∧
    (capture dataWidth target state).1.owned=state.owned := ⟨rfl,rfl,rfl⟩

def instruction (dataWidth : Nat) (target : Source) (operand : Operand) (state : State dataWidth) : State dataWidth×Nat :=
  let loaded:=load dataWidth operand state
  let copied:=capture dataWidth target loaded.1
  (copied.1,loaded.2+copied.2)

theorem instruction_refines (dataWidth : Nat) (target : Source) (operand : Operand) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (instruction dataWidth target operand state).1.current.control physical ∧
    Cache dataWidth (instruction dataWidth target operand state).1.current.control.bank.bank.backend ∧
    OwnedRep (instruction dataWidth target operand state).1 input ∧
    (∀ other,(instruction dataWidth target operand state).1.current.control.bank.bank.incoming other=
      if other=target then WordHashCommonRAM.data (layout dataWidth budget) (meaning operand input physical)
      else state.current.control.bank.bank.incoming other) ∧
    (instruction dataWidth target operand state).2≤6 := by
  have hl:=load_refines dataWidth operand state input physical h cache owned
  have hp:=load_preserves dataWidth operand state
  refine ⟨hl.1,hl.2.1,?_,?_,?_⟩
  · intro source
    exact (congrArg (fun words=>words source) hp.1).trans (owned source)
  · intro other
    change (if other=target then (load dataWidth operand state).1.current.control.bank.bank.backend.extra .value
      else (load dataWidth operand state).1.current.control.bank.bank.incoming other)=_
    rw [hl.2.2.1,hp.2]
  · change (load dataWidth operand state).2+1≤6
    have hc:=hl.2.2.2
    omega

def profile (dataWidth : Nat) (plan : Source→Operand) : List Source→State dataWidth→State dataWidth×Nat
  | [],state => (state,0)
  | target::rest,state =>
    let first:=instruction dataWidth target (plan target) state
    let tail:=profile dataWidth plan rest first.1
    (tail.1,first.2+tail.2)

theorem profile_refines (dataWidth : Nat) (plan : Source→Operand) (code : List Source) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (profile dataWidth plan code state).1.current.control physical ∧
    Cache dataWidth (profile dataWidth plan code state).1.current.control.bank.bank.backend ∧
    OwnedRep (profile dataWidth plan code state).1 input ∧
    (∀ source,(profile dataWidth plan code state).1.current.control.bank.bank.incoming source=
      if source∈code then WordHashCommonRAM.data (layout dataWidth budget) (meaning (plan source) input physical)
      else state.current.control.bank.bank.incoming source) ∧
    (profile dataWidth plan code state).2≤6*code.length := by
  induction code generalizing state with
  | nil => exact ⟨h,cache,owned,by intro source; simp only [profile,List.not_mem_nil,ite_false],by simp only [profile,List.length_nil,Nat.mul_zero,Nat.le_refl]⟩
  | cons target rest ih =>
    have hh:=instruction_refines dataWidth target (plan target) state input physical h cache owned
    have ht:=ih (instruction dataWidth target (plan target) state).1 hh.1 hh.2.1 hh.2.2.1
    refine ⟨ht.1,ht.2.1,ht.2.2.1,?_,?_⟩
    · intro source
      change (profile dataWidth plan rest (instruction dataWidth target (plan target) state).1).1.current.control.bank.bank.incoming source = _
      have hv:=ht.2.2.2.1 source
      rw [hh.2.2.2.1 source] at hv
      by_cases same : source=target <;> by_cases member : source∈rest <;>
        simpa [List.mem_cons,same,member] using hv
    · have hc:=Nat.add_le_add hh.2.2.2.2 ht.2.2.2.2
      simpa only [profile,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm] using hc

attribute [local irreducible] profile

def produce (dataWidth : Nat) (plan : Source→Operand) (state : State dataWidth) : State dataWidth×Nat :=
  profile dataWidth plan WordHashCommonBackendIngress.sources state

theorem initialized_values (dataWidth : Nat) (plan : Source→Operand) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (produce dataWidth plan state).1.current.control physical ∧
    Cache dataWidth (produce dataWidth plan state).1.current.control.bank.bank.backend ∧
    OwnedRep (produce dataWidth plan state).1 input ∧
    (∀ source,(produce dataWidth plan state).1.current.control.bank.bank.incoming source=
      WordHashCommonRAM.data (layout dataWidth budget) (meaning (plan source) input physical)) ∧
    (produce dataWidth plan state).2≤174 := by
  have hp:=profile_refines dataWidth plan WordHashCommonBackendIngress.sources state input physical h cache owned
  refine ⟨hp.1,hp.2.1,hp.2.2.1,?_,?_⟩
  · intro source
    have hv:=hp.2.2.2.1 source
    rw [ite_eq_left (WordHashCommonBackendIngress.sources_complete source)] at hv
    exact hv
  · exact hp.2.2.2.2

def refreshPlan (destination : Bool) : Source→Operand
  | .frame field => .stored (.frame field)
  | .packet field => .stored (.packet field)
  | .argument .start => .counter (WordHashCommonBackendCounterResult.headCounter destination)
  | .argument .capacity => .counter (WordHashCommonBackendCounterResult.liveCounter destination)
  | .argument .initialized => .current (.literal 0)
  | .argument .live => .current (.literal 0)

def refreshInput {dataWidth : Nat} (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashInteriorPorts.source input.frame
    ⟨physical.core.store.heap,
      WordHashCommonBackendControlState.value physical (WordHashCommonBackendCounterResult.headCounter destination),
      WordHashCommonBackendControlState.value physical (WordHashCommonBackendCounterResult.liveCounter destination)⟩ input.packet

theorem refresh_plan_meaning (dataWidth : Nat) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (source : Source) :
    meaning (refreshPlan destination source) input physical=
      WordHashCallerIngress.read (refreshInput destination input physical) source := by
  cases source with
  | frame field => rfl
  | packet field => rfl
  | argument field => cases field <;> rfl

theorem refresh_input_refines (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (produce dataWidth (refreshPlan destination) state).1.current.control physical ∧
    Cache dataWidth (produce dataWidth (refreshPlan destination) state).1.current.control.bank.bank.backend ∧
    OwnedRep (produce dataWidth (refreshPlan destination) state).1 input ∧
    WordHashCommonBackendIngress.InputRep (produce dataWidth (refreshPlan destination) state).1.current.control.bank.bank
      (refreshInput destination input physical) ∧
    (produce dataWidth (refreshPlan destination) state).2≤174 := by
  have hp:=initialized_values dataWidth (refreshPlan destination) state input physical h cache owned
  refine ⟨hp.1,hp.2.1,hp.2.2.1,?_,hp.2.2.2.2⟩
  intro source
  exact (hp.2.2.2.1 source).trans
    (congrArg (WordHashCommonRAM.data (layout dataWidth budget))
      (refresh_plan_meaning dataWidth destination input physical source))

def Ready (dataWidth : Nat) (state : State dataWidth) : Prop :=
  Cache dataWidth state.current.control.bank.bank.backend ∧
    ∃ input physical,Rep state.current.control physical ∧ OwnedRep state input

theorem boot_ready (dataWidth : Nat) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.current.control.bank.bank.backend) :
    Ready dataWidth (WordHashCommonBackendOwnedCaller.boot dataWidth state).1 := by
  obtain ⟨cache,physical,h⟩:=ready
  have hp:=WordHashCommonBackendOwnedCaller.boot_correct_cost dataWidth state physical h cache
  exact ⟨hp.2.1,WordHashCommonBackendIncomingBuild.input physical,
    WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical,hp.1,hp.2.2.1⟩

theorem refresh_bank_ready (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : Ready dataWidth state) :
    WordHashCommonBackendBankState.Ready dataWidth
      (produce dataWidth (refreshPlan destination) state).1.current.control.bank.bank := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=refresh_input_refines dataWidth destination state input physical h cache owned
  exact ⟨hp.2.1,physical.core,refreshInput destination input physical,hp.1.1,hp.2.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedInput
