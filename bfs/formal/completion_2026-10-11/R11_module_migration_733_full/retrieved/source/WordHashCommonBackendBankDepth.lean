module
public import WordHashCommonBackendBankState
public import WordHashCommonBackendUnlinkChain

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBankDepth
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCore (CoreRep)

structure CoreState (cfg : WordHashCommonLayout.Layout) where
  bank : WordHashCommonBackendIngress.CoreState cfg
  depth : Word (width cfg)

abbrev State (dataWidth : Nat) := CoreState (layout dataWidth budget)

inductive CPURegister where
  | existing (register : WordHashCommonBackendIngress.CPURegister)
  | depth
  deriving DecidableEq

def registers : List CPURegister := WordHashCommonBackendIngress.registers.map CPURegister.existing ++ [.depth]

theorem registers_complete (register : CPURegister) : register∈registers := by
  cases register with
  | existing register =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨register,WordHashCommonBackendIngress.registers_complete register,rfl⟩)
  | depth => exact List.mem_append_right _ (by decide)

theorem registers_length : registers.length=51 := by
  simp only [registers,List.length_append,List.length_map,WordHashCommonBackendIngress.registers_length,List.length_cons,List.length_nil]

-- The incoming depth word is arbitrary; readiness does not assume it is zero
-- or even an embedded data word. The actual initializer establishes that.
def Ready (dataWidth : Nat) (state : State dataWidth) : Prop := WordHashCommonBackendBankState.Ready dataWidth state.bank
abbrev Live (dataWidth : Nat) := {state : State dataWidth // Ready dataWidth state}

def bankLive {dataWidth : Nat} (state : Live dataWidth) : WordHashCommonBackendBankState.Live dataWidth :=
  ⟨state.val.bank,state.property⟩

def rawDepth {dataWidth : Nat} (state : Live dataWidth) : WordHashCommonBackendDepth.State dataWidth :=
  ⟨state.val.bank.backend,state.val.depth⟩

def clearDepth (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonBackendUnlinkControl.Live dataWidth × Nat :=
  let result:=WordHashCommonBackendDepth.execute (WordHashCommonBackendUnlink.initialProgram dataWidth) (rawDepth state)
  let valid : WordHashCommonBackendUnlinkControl.Ready dataWidth result.1 := by
    obtain ⟨cache,physical,input,h,hi⟩:=state.property
    have hs:=WordHashCommonBackendUnlink.initial_snapshot dataWidth (rawDepth state)
    exact ⟨WordHashCommonBackendSnapshot.transport_cache cache hs,physical,word dataWidth 0,
      ⟨WordHashCommonBackendCore.snapshot_core physical h hs,WordHashCommonBackendUnlink.initial_depth dataWidth (rawDepth state)⟩⟩
  (⟨result.1,valid⟩,result.2)

theorem initialize_count (dataWidth : Nat) (state : Live dataWidth) : (clearDepth dataWidth state).2=2 := rfl

theorem initialize_refines (dataWidth : Nat) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.bank.backend physical) :
    WordHashCommonBackendDepth.Rep dataWidth (clearDepth dataWidth state).1.val physical (word dataWidth 0) :=
  ⟨WordHashCommonBackendCore.snapshot_core physical h (WordHashCommonBackendUnlink.initial_snapshot dataWidth (rawDepth state)),
    WordHashCommonBackendUnlink.initial_depth dataWidth (rawDepth state)⟩

def liftBank (dataWidth : Nat) (state : Live dataWidth)
    (result : WordHashCommonBackendBankState.Live dataWidth × Nat) : Live dataWidth × Nat :=
  (⟨{state.val with bank:=result.1.val},result.1.property⟩,result.2)

theorem lift_bank_refines (dataWidth : Nat) (state : Live dataWidth)
    (result : WordHashCommonBackendBankState.Live dataWidth × Nat)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth result.1.val.backend physical)
    (chargeBound : Nat) (hc : result.2≤chargeBound) :
    CoreRep dataWidth (liftBank dataWidth state result).1.val.bank.backend physical ∧
    (liftBank dataWidth state result).2≤chargeBound := ⟨h,hc⟩

def liftDepth (dataWidth : Nat) (state : Live dataWidth)
    (result : WordHashCommonBackendUnlinkControl.Live dataWidth × Nat) : Live dataWidth × Nat :=
  let next : State dataWidth:=⟨{state.val.bank with backend:=result.1.val.backend},result.1.val.depth⟩
  let valid : Ready dataWidth next := by
    obtain ⟨cache,physical,depth,h⟩:=result.1.property
    obtain ⟨_,_,input,_,hi⟩:=state.property
    exact ⟨cache,physical,input,h.1,hi⟩
  (⟨next,valid⟩,result.2)

theorem lift_depth_refines (dataWidth : Nat) (state : Live dataWidth)
    (result : WordHashCommonBackendUnlinkControl.Live dataWidth × Nat)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (h : WordHashCommonBackendDepth.Rep dataWidth result.1.val physical depth)
    (chargeBound : Nat) (hc : result.2≤chargeBound) :
    CoreRep dataWidth (liftDepth dataWidth state result).1.val.bank.backend physical ∧
    (liftDepth dataWidth state result).1.val.depth=WordHashCommonRAM.data (layout dataWidth budget) depth ∧
    (liftDepth dataWidth state result).2≤chargeBound := ⟨h.1,h.2,hc⟩

end DynamicLexBFS.WordHashCommonBackendBankDepth
