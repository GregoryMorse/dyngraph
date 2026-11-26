module
public import WordHashCommonBackendBankDepth
public import WordHashPhysicalCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendControlState
open WordHashLookupPacket (Word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)

inductive Counter where
  | oldHead | oldCount | newHead | newCount
  deriving DecidableEq

def counters : List Counter := [.oldHead,.oldCount,.newHead,.newCount]

theorem counters_complete (counter : Counter) : counter∈counters := by
  cases counter <;> decide

theorem counters_length : counters.length=4 := rfl

structure CoreState (cfg : WordHashCommonLayout.Layout) where
  bank : WordHashCommonBackendBankDepth.CoreState cfg
  counters : Counter→Word (width cfg)

abbrev State (dataWidth : Nat) := CoreState (layout dataWidth budget)

inductive CPURegister where
  | existing (register : WordHashCommonBackendBankDepth.CPURegister)
  | counter (counter : Counter)
  deriving DecidableEq

def registers : List CPURegister :=
  WordHashCommonBackendBankDepth.registers.map CPURegister.existing ++ counters.map CPURegister.counter

theorem registers_complete (register : CPURegister) : register∈registers := by
  cases register with
  | existing register =>
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨register,WordHashCommonBackendBankDepth.registers_complete register,rfl⟩)
  | counter counter =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨counter,counters_complete counter,rfl⟩)

theorem registers_length : registers.length=55 := by
  simp only [registers,List.length_append,List.length_map,
    WordHashCommonBackendBankDepth.registers_length,counters_length]

def readExisting {dataWidth : Nat} (state : State dataWidth) : WordHashCommonBackendBankDepth.CPURegister→Word (width (layout dataWidth budget))
  | .depth => state.bank.depth
  | .existing (.incoming source) => state.bank.bank.incoming source
  | .existing (.existing (.extra field)) => state.bank.bank.backend.extra field
  | .existing (.existing (.existing .base)) => state.bank.bank.backend.machine.base
  | .existing (.existing (.existing .mask)) => state.bank.bank.backend.machine.mask
  | .existing (.existing (.existing (.ordinary register))) => state.bank.bank.backend.machine.core.registers register

def read {dataWidth : Nat} (state : State dataWidth) : CPURegister→Word (width (layout dataWidth budget))
  | .existing register => readExisting state register
  | .counter counter => state.counters counter

def sourceRegister (source : WordHashCommonBackendMachine.Field) : CPURegister :=
  .existing (.existing (.existing (.extra source)))

-- A single move between two enumerated common-word CPU registers.
def capture (dataWidth : Nat) (source : WordHashCommonBackendMachine.Field) (target : Counter)
    (state : State dataWidth) : State dataWidth×Nat :=
  ({state with counters:=fun counter=>if counter=target then state.bank.bank.backend.extra source else state.counters counter},1)

theorem capture_value (dataWidth : Nat) (source : WordHashCommonBackendMachine.Field) (target : Counter)
    (state : State dataWidth) :
    (capture dataWidth source target state).1.counters target=state.bank.bank.backend.extra source := by
  simp only [capture,ite_true]

theorem capture_other (dataWidth : Nat) (source : WordHashCommonBackendMachine.Field) (target other : Counter)
    (state : State dataWidth) (h : other≠target) :
    (capture dataWidth source target state).1.counters other=state.counters other := by
  simp only [capture,h,ite_false]

theorem capture_bank (dataWidth : Nat) (source : WordHashCommonBackendMachine.Field) (target : Counter)
    (state : State dataWidth) : (capture dataWidth source target state).1.bank=state.bank := rfl

theorem capture_count (dataWidth : Nat) (source : WordHashCommonBackendMachine.Field) (target : Counter)
    (state : State dataWidth) : (capture dataWidth source target state).2=1 := rfl

theorem capture_read (dataWidth : Nat) (source : WordHashCommonBackendMachine.Field) (target : Counter)
    (state : State dataWidth) (register : CPURegister) :
    read (capture dataWidth source target state).1 register=
      if register=CPURegister.counter target then read state (sourceRegister source) else read state register := by
  cases register with
  | existing register => simp [read,readExisting,capture]
  | counter counter => simp [read,sourceRegister,readExisting,capture]

def value {dataWidth : Nat} (physical : WordHashPhysicalControl.State dataWidth) : Counter→Word dataWidth
  | .oldHead => physical.oldHead
  | .oldCount => physical.oldCount
  | .newHead => physical.newHead
  | .newCount => physical.newCount

def Rep {dataWidth : Nat} (state : State dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Prop :=
  WordHashCommonBackendCore.CoreRep dataWidth state.bank.bank.backend physical.core ∧
    ∀ counter,state.counters counter=WordHashCommonRAM.data (layout dataWidth budget) (value physical counter)

end DynamicLexBFS.WordHashCommonBackendControlState
