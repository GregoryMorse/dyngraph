module
public import WordHashCommonBackendCPUOwnedCopies

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPULenses
open WordHashLookupPacket (Word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (CPURegister State)

def metaGet {cfg : Layout} (state : WordHashCommonMetadataMachine.State cfg) :
    WordHashCommonMetadataMachine.PrivateRegister → Word (width cfg)
  | .ordinary register => state.core.registers register
  | .base => state.base
  | .mask => state.mask

def metaPut {cfg : Layout} (state : WordHashCommonMetadataMachine.State cfg)
    (destination : WordHashCommonMetadataMachine.PrivateRegister) (value : Word (width cfg)) : WordHashCommonMetadataMachine.State cfg :=
  match destination with
  | .ordinary register => {state with core:=WordHashCommonPrimitive.put state.core register value}
  | .base => {state with base:=value}
  | .mask => {state with mask:=value}

theorem meta_put_read {cfg : Layout} (state : WordHashCommonMetadataMachine.State cfg)
    (destination target : WordHashCommonMetadataMachine.PrivateRegister) (value : Word (width cfg)) :
    metaGet (metaPut state destination value) target=if target=destination then value else metaGet state target := by
  cases destination with
  | ordinary destination =>
    cases target with
    | ordinary target => simp only [metaGet,metaPut,WordHashCommonPrimitive.put,WordHashCommonMetadataMachine.PrivateRegister.ordinary.injEq]
    | base | mask => rfl
  | base => cases target <;> rfl
  | mask => cases target <;> rfl

theorem meta_put_memory {cfg : Layout} (state : WordHashCommonMetadataMachine.State cfg)
    (destination : WordHashCommonMetadataMachine.PrivateRegister) (value : Word (width cfg)) :
    (metaPut state destination value).core.memory=state.core.memory := by cases destination <;> rfl

def backendGet {cfg : Layout} (state : WordHashCommonBackendMachine.CoreState cfg) :
    WordHashCommonBackendMachine.CPURegister → Word (width cfg)
  | .existing register => metaGet state.machine register
  | .extra field => state.extra field

def backendPut {cfg : Layout} (state : WordHashCommonBackendMachine.CoreState cfg)
    (destination : WordHashCommonBackendMachine.CPURegister) (value : Word (width cfg)) : WordHashCommonBackendMachine.CoreState cfg :=
  match destination with
  | .existing register => {state with machine:=metaPut state.machine register value}
  | .extra field => {state with extra:=fun target=>if target=field then value else state.extra target}

theorem backend_put_read {cfg : Layout} (state : WordHashCommonBackendMachine.CoreState cfg)
    (destination target : WordHashCommonBackendMachine.CPURegister) (value : Word (width cfg)) :
    backendGet (backendPut state destination value) target=if target=destination then value else backendGet state target := by
  cases destination with
  | existing destination =>
    cases target with
    | existing target => simpa only [backendGet,backendPut,WordHashCommonBackendMachine.CPURegister.existing.injEq] using meta_put_read state.machine destination target value
    | extra target => rfl
  | extra destination =>
    cases target with
    | existing target => rfl
    | extra target => simp only [backendGet,backendPut,WordHashCommonBackendMachine.CPURegister.extra.injEq]

theorem backend_put_memory {cfg : Layout} (state : WordHashCommonBackendMachine.CoreState cfg)
    (destination : WordHashCommonBackendMachine.CPURegister) (value : Word (width cfg)) :
    (backendPut state destination value).machine.core.memory=state.machine.core.memory := by
  cases destination with
  | existing destination => exact meta_put_memory state.machine destination value
  | extra destination => rfl

def ingressGet {cfg : Layout} (state : WordHashCommonBackendIngress.CoreState cfg) :
    WordHashCommonBackendIngress.CPURegister → Word (width cfg)
  | .existing register => backendGet state.backend register
  | .incoming source => state.incoming source

def ingressPut {cfg : Layout} (state : WordHashCommonBackendIngress.CoreState cfg)
    (destination : WordHashCommonBackendIngress.CPURegister) (value : Word (width cfg)) : WordHashCommonBackendIngress.CoreState cfg :=
  match destination with
  | .existing register => {state with backend:=backendPut state.backend register value}
  | .incoming source => {state with incoming:=fun target=>if target=source then value else state.incoming target}

theorem ingress_put_read {cfg : Layout} (state : WordHashCommonBackendIngress.CoreState cfg)
    (destination target : WordHashCommonBackendIngress.CPURegister) (value : Word (width cfg)) :
    ingressGet (ingressPut state destination value) target=if target=destination then value else ingressGet state target := by
  cases destination with
  | existing destination =>
    cases target with
    | existing target => simpa only [ingressGet,ingressPut,WordHashCommonBackendIngress.CPURegister.existing.injEq] using backend_put_read state.backend destination target value
    | incoming target => rfl
  | incoming destination =>
    cases target with
    | existing target => rfl
    | incoming target => simp only [ingressGet,ingressPut,WordHashCommonBackendIngress.CPURegister.incoming.injEq]

theorem ingress_put_memory {cfg : Layout} (state : WordHashCommonBackendIngress.CoreState cfg)
    (destination : WordHashCommonBackendIngress.CPURegister) (value : Word (width cfg)) :
    (ingressPut state destination value).backend.machine.core.memory=state.backend.machine.core.memory := by
  cases destination with
  | existing destination => exact backend_put_memory state.backend destination value
  | incoming destination => rfl

def depthGet {cfg : Layout} (state : WordHashCommonBackendBankDepth.CoreState cfg) :
    WordHashCommonBackendBankDepth.CPURegister → Word (width cfg)
  | .existing register => ingressGet state.bank register
  | .depth => state.depth

def depthPut {cfg : Layout} (state : WordHashCommonBackendBankDepth.CoreState cfg)
    (destination : WordHashCommonBackendBankDepth.CPURegister) (value : Word (width cfg)) : WordHashCommonBackendBankDepth.CoreState cfg :=
  match destination with
  | .existing register => {state with bank:=ingressPut state.bank register value}
  | .depth => {state with depth:=value}

theorem depth_put_read {cfg : Layout} (state : WordHashCommonBackendBankDepth.CoreState cfg)
    (destination target : WordHashCommonBackendBankDepth.CPURegister) (value : Word (width cfg)) :
    depthGet (depthPut state destination value) target=if target=destination then value else depthGet state target := by
  cases destination with
  | existing destination =>
    cases target with
    | existing target => simpa only [depthGet,depthPut,WordHashCommonBackendBankDepth.CPURegister.existing.injEq] using ingress_put_read state.bank destination target value
    | depth => rfl
  | depth => cases target <;> rfl

theorem depth_put_memory {cfg : Layout} (state : WordHashCommonBackendBankDepth.CoreState cfg)
    (destination : WordHashCommonBackendBankDepth.CPURegister) (value : Word (width cfg)) :
    (depthPut state destination value).bank.backend.machine.core.memory=state.bank.backend.machine.core.memory := by
  cases destination with
  | existing destination => exact ingress_put_memory state.bank destination value
  | depth => rfl

def controlGet {cfg : Layout} (state : WordHashCommonBackendControlState.CoreState cfg) :
    WordHashCommonBackendControlState.CPURegister → Word (width cfg)
  | .existing register => depthGet state.bank register
  | .counter counter => state.counters counter

def controlPut {cfg : Layout} (state : WordHashCommonBackendControlState.CoreState cfg)
    (destination : WordHashCommonBackendControlState.CPURegister) (value : Word (width cfg)) : WordHashCommonBackendControlState.CoreState cfg :=
  match destination with
  | .existing register => {state with bank:=depthPut state.bank register value}
  | .counter counter => {state with counters:=fun target=>if target=counter then value else state.counters target}

theorem control_put_read {cfg : Layout} (state : WordHashCommonBackendControlState.CoreState cfg)
    (destination target : WordHashCommonBackendControlState.CPURegister) (value : Word (width cfg)) :
    controlGet (controlPut state destination value) target=if target=destination then value else controlGet state target := by
  cases destination with
  | existing destination =>
    cases target with
    | existing target => simpa only [controlGet,controlPut,WordHashCommonBackendControlState.CPURegister.existing.injEq] using depth_put_read state.bank destination target value
    | counter target => rfl
  | counter destination =>
    cases target with
    | existing target => rfl
    | counter target => simp only [controlGet,controlPut,WordHashCommonBackendControlState.CPURegister.counter.injEq]

theorem control_put_memory {cfg : Layout} (state : WordHashCommonBackendControlState.CoreState cfg)
    (destination : WordHashCommonBackendControlState.CPURegister) (value : Word (width cfg)) :
    (controlPut state destination value).bank.bank.backend.machine.core.memory=state.bank.bank.backend.machine.core.memory := by
  cases destination with
  | existing destination => exact depth_put_memory state.bank destination value
  | counter destination => rfl

def limitGet {cfg : Layout} (state : WordHashCommonBackendControlLimit.CoreState cfg) :
    WordHashCommonBackendControlLimit.CPURegister → Word (width cfg)
  | .existing register => controlGet state.control register
  | .limit => state.limit

def limitPut {cfg : Layout} (state : WordHashCommonBackendControlLimit.CoreState cfg)
    (destination : WordHashCommonBackendControlLimit.CPURegister) (value : Word (width cfg)) : WordHashCommonBackendControlLimit.CoreState cfg :=
  match destination with
  | .existing register => {state with control:=controlPut state.control register value}
  | .limit => {state with limit:=value}

theorem limit_put_read {cfg : Layout} (state : WordHashCommonBackendControlLimit.CoreState cfg)
    (destination target : WordHashCommonBackendControlLimit.CPURegister) (value : Word (width cfg)) :
    limitGet (limitPut state destination value) target=if target=destination then value else limitGet state target := by
  cases destination with
  | existing destination =>
    cases target with
    | existing target => simpa only [limitGet,limitPut,WordHashCommonBackendControlLimit.CPURegister.existing.injEq] using control_put_read state.control destination target value
    | limit => rfl
  | limit => cases target <;> rfl

theorem limit_put_memory {cfg : Layout} (state : WordHashCommonBackendControlLimit.CoreState cfg)
    (destination : WordHashCommonBackendControlLimit.CPURegister) (value : Word (width cfg)) :
    (limitPut state destination value).control.bank.bank.backend.machine.core.memory=state.control.bank.bank.backend.machine.core.memory := by
  cases destination with
  | existing destination => exact control_put_memory state.control destination value
  | limit => rfl

def get {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg) : CPURegister → Word (width cfg)
  | .existing register => limitGet state.current register
  | .owned source => state.owned source

def put {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg)
    (destination : CPURegister) (value : Word (width cfg)) : WordHashCommonBackendOwnedCaller.CoreState cfg :=
  match destination with
  | .existing register => {state with current:=limitPut state.current register value}
  | .owned source => {state with owned:=fun target=>if target=source then value else state.owned target}

def memory {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg) : WordHashCommonRAM.Memory cfg :=
  state.current.control.bank.bank.backend.machine.core.memory

theorem put_read {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg)
    (destination target : CPURegister) (value : Word (width cfg)) :
    get (put state destination value) target=if target=destination then value else get state target := by
  cases destination with
  | existing destination =>
    cases target with
    | existing target => simpa only [get,put,CPURegister.existing.injEq] using limit_put_read state.current destination target value
    | owned target => rfl
  | owned destination =>
    cases target with
    | existing target => rfl
    | owned target => simp only [get,put,CPURegister.owned.injEq]

theorem put_memory {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg)
    (destination : CPURegister) (value : Word (width cfg)) : memory (put state destination value)=memory state := by
  cases destination with
  | existing destination => exact limit_put_memory state.current destination value
  | owned destination => rfl

theorem actual_read (dataWidth : Nat) (state : State dataWidth) (register : CPURegister) :
    get state register=WordHashCommonBackendOwnedCaller.read state register := by
  cases register with
  | owned source => rfl
  | existing register =>
    cases register with
    | limit => rfl
    | existing register =>
      cases register with
      | counter counter => rfl
      | existing register =>
        cases register with
        | depth => rfl
        | existing register =>
          cases register with
          | incoming source => rfl
          | existing register =>
            cases register with
            | extra field => rfl
            | existing register => cases register <;> rfl

theorem actual_put_read (dataWidth : Nat) (state : State dataWidth)
    (destination target : CPURegister) (value : Word (width (layout dataWidth budget))) :
    WordHashCommonBackendOwnedCaller.read (put state destination value) target=
      if target=destination then value else WordHashCommonBackendOwnedCaller.read state target := by
  rw [←actual_read,put_read,actual_read]

theorem actual_capture (dataWidth : Nat) (state : State dataWidth) (source : WordHashCallerIngress.Source) :
    (WordHashCommonBackendOwnedCaller.capture dataWidth source state).1=
      put state (.owned source) (state.current.control.bank.bank.incoming source) := rfl

def withMemory {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg)
    (next : WordHashCommonRAM.Memory cfg) : WordHashCommonBackendOwnedCaller.CoreState cfg :=
  {state with current:={state.current with control:={state.current.control with
    bank:={state.current.control.bank with bank:={state.current.control.bank.bank with
      backend:={state.current.control.bank.bank.backend with
        machine:={state.current.control.bank.bank.backend.machine with
          core:={state.current.control.bank.bank.backend.machine.core with memory:=next}}}}}}}}

theorem memory_with_memory {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg)
    (next : WordHashCommonRAM.Memory cfg) : memory (withMemory state next)=next := rfl

theorem get_with_memory {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg)
    (next : WordHashCommonRAM.Memory cfg) (register : CPURegister) : get (withMemory state next) register=get state register := by
  cases register with
  | owned source => rfl
  | existing register =>
    cases register with
    | limit => rfl
    | existing register =>
      cases register with
      | counter counter => rfl
      | existing register =>
        cases register with
        | depth => rfl
        | existing register =>
          cases register with
          | incoming source => rfl
          | existing register =>
            cases register with
            | extra field => rfl
            | existing register => cases register <;> rfl

theorem with_memory_id {cfg : Layout} (state : WordHashCommonBackendOwnedCaller.CoreState cfg) :
    withMemory state (memory state)=state := rfl

end DynamicLexBFS.WordHashCommonBackendCPULenses
