module
public import WordHashCommonBackendControlRefresh

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendControlLimit
open WordHashLookupPacket (Word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)

structure CoreState (cfg : WordHashCommonLayout.Layout) where
  control : WordHashCommonBackendControlState.CoreState cfg
  limit : Word (width cfg)

abbrev State (dataWidth : Nat) := CoreState (layout dataWidth budget)

inductive CPURegister where
  | existing (register : WordHashCommonBackendControlState.CPURegister)
  | limit
  deriving DecidableEq

def registers : List CPURegister :=
  WordHashCommonBackendControlState.registers.map CPURegister.existing ++ [.limit]

theorem registers_complete (register : CPURegister) : register∈registers := by
  cases register with
  | existing register =>
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨register,WordHashCommonBackendControlState.registers_complete register,rfl⟩)
  | limit => exact List.mem_append_right _ (by decide)

theorem registers_length : registers.length=56 := by
  simp only [registers,List.length_append,List.length_map,WordHashCommonBackendControlState.registers_length,
    List.length_cons,List.length_nil]

def read {dataWidth : Nat} (state : State dataWidth) : CPURegister→Word (width (layout dataWidth budget))
  | .existing register => WordHashCommonBackendControlState.read state.control register
  | .limit => state.limit

-- A move to a distinct owned CPU word; no interpreter-control RAM is reused.
def capture (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  ({state with limit:=state.control.bank.bank.backend.extra .value},1)

theorem capture_read (dataWidth : Nat) (state : State dataWidth) (register : CPURegister) :
    read (capture dataWidth state).1 register=
      if register=CPURegister.limit then
        read state (.existing (WordHashCommonBackendControlState.sourceRegister .value)) else read state register := by
  cases register <;> rfl

def save (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let loaded:=WordHashCommonBackendMachine.execute
    (WordHashCommonBackendActions.source dataWidth (.register (.argument .live))) state.control.bank.bank.backend
  let staged : State dataWidth:={state with control:={state.control with bank:={state.control.bank with
    bank:={state.control.bank.bank with backend:=loaded.1}}}}
  let result:=capture dataWidth staged
  (result.1,loaded.2+result.2)

theorem save_refines (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.control.bank.bank.backend) :
    CoreRep dataWidth (save dataWidth state).1.control.bank.bank.backend physical ∧
    Cache dataWidth (save dataWidth state).1.control.bank.bank.backend ∧
    (save dataWidth state).1.limit=WordHashCommonRAM.data (layout dataWidth budget)
      (physical.store.registers (.argument .live)) ∧ (save dataWidth state).2≤6 := by
  obtain ⟨address,oldValue,hr⟩:=h
  have hp:=WordHashCommonBackendAtomic.source_refines dataWidth (.register (.argument .live))
    state.control.bank.bank.backend ⟨physical,address,oldValue⟩ hr cache
  refine ⟨WordHashCommonBackendCore.full_core dataWidth _ _ hp.1,hp.2,hp.1.fields .value,?_⟩
  have hc:=WordHashCommonBackendAtomic.source_count dataWidth (.register (.argument .live)) state.control.bank.bank.backend
  change (WordHashCommonBackendMachine.execute
    (WordHashCommonBackendActions.source dataWidth (.register (.argument .live))) state.control.bank.bank.backend).2+1≤6
  omega

theorem save_preserves (dataWidth : Nat) (state : State dataWidth) :
    (save dataWidth state).1.control.bank.depth=state.control.bank.depth ∧
    (save dataWidth state).1.control.bank.bank.incoming=state.control.bank.bank.incoming ∧
    (save dataWidth state).1.control.counters=state.control.counters ∧
    (save dataWidth state).1.control.bank.bank.backend.extra .address=state.control.bank.bank.backend.extra .address := by
  refine ⟨rfl,rfl,rfl,?_⟩
  exact WordHashCommonBackendExtraFrame.execute_preserves dataWidth .address _
    (WordHashCommonBackendExtraFrame.source_preserves_address dataWidth (.register (.argument .live))) state.control.bank.bank.backend

def restore (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let loaded:=WordHashCommonBackendMachine.put state.control.bank.bank.backend .value state.limit
  let result:=WordHashCommonBackendMachine.execute
    (WordHashCommonBackendActions.writeRegister dataWidth (.argument .live)) loaded
  ({state with control:={state.control with bank:={state.control.bank with
    bank:={state.control.bank.bank with backend:=result.1}}}},1+result.2)

theorem restore_refines (dataWidth : Nat) (state : State dataWidth) (limit : Word dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.control.bank.bank.backend)
    (held : state.limit=WordHashCommonRAM.data (layout dataWidth budget) limit) :
    CoreRep dataWidth (restore dataWidth state).1.control.bank.bank.backend
      (WordHashPhysicalCaller.write (.argument .live) limit physical) ∧
    Cache dataWidth (restore dataWidth state).1.control.bank.bank.backend ∧ (restore dataWidth state).2≤6 := by
  obtain ⟨address,oldValue,hr⟩:=h
  let loaded:=WordHashCommonBackendMachine.put state.control.bank.bank.backend .value state.limit
  have hp : WordHashCommonBackendRepresentation.Rep dataWidth loaded ⟨physical,address,limit⟩ := by
    dsimp only [loaded]
    rw [held]
    exact WordHashCommonBackendWrites.put_rep state.control.bank.bank.backend ⟨physical,address,oldValue⟩ hr .value limit
  have hc : Cache dataWidth loaded := WordHashCommonBackendWrites.cache_memory _ _ cache rfl rfl rfl
  have hw:=WordHashCommonBackendAtomic.write_register_refines dataWidth (.argument .live) loaded ⟨physical,address,limit⟩ hp hc
  refine ⟨WordHashCommonBackendCore.full_core dataWidth _ _ hw.1,hw.2,?_⟩
  have hn:=WordHashCommonBackendActions.write_register_count dataWidth (.argument .live) loaded
  change 1+(WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.writeRegister dataWidth (.argument .live)) loaded).2≤6
  omega

theorem restore_preserves (dataWidth : Nat) (state : State dataWidth) :
    (restore dataWidth state).1.control.bank.depth=state.control.bank.depth ∧
    (restore dataWidth state).1.control.bank.bank.incoming=state.control.bank.bank.incoming ∧
    (restore dataWidth state).1.control.counters=state.control.counters ∧
    (restore dataWidth state).1.limit=state.limit ∧
    (restore dataWidth state).1.control.bank.bank.backend.extra .address=state.control.bank.bank.backend.extra .address := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  have hw:=WordHashCommonBackendExtraFrame.execute_preserves dataWidth .address _
    (WordHashCommonBackendExtraFrame.write_preserves_address dataWidth (.argument .live))
    (WordHashCommonBackendMachine.put state.control.bank.bank.backend .value state.limit)
  exact hw.trans (WordHashCommonBackendMachine.put_other state.control.bank.bank.backend .value .address _ (by decide))

theorem restored_limit {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) (limit : Word dataWidth) :
    WordHashCommonBackendArgumentStage.limit (WordHashPhysicalCaller.write (.argument .live) limit physical)=limit := by
  rfl

def replaceControl (dataWidth : Nat) (state : State dataWidth)
    (result : WordHashCommonBackendControlState.State dataWidth×Nat) : State dataWidth×Nat :=
  ({state with control:=result.1},result.2)

theorem replace_keeps_limit (dataWidth : Nat) (state : State dataWidth)
    (result : WordHashCommonBackendControlState.State dataWidth×Nat) :
    (replaceControl dataWidth state result).1.limit=state.limit := rfl

def keepAcrossRefresh (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.control.bank.bank.backend) : State dataWidth×Nat :=
  replaceControl dataWidth state (WordHashCommonBackendControlRefresh.fromBoot dataWidth destination state.control ready)

theorem refresh_keeps_limit (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.control.bank.bank.backend) :
    (keepAcrossRefresh dataWidth destination state ready).1.limit=state.limit :=
  replace_keeps_limit dataWidth state (WordHashCommonBackendControlRefresh.fromBoot dataWidth destination state.control ready)

theorem refresh_correct_cost (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.control.bank.bank.backend)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.control.bank.bank.backend) :
    WordHashCommonBackendControlState.Rep (keepAcrossRefresh dataWidth destination state ready).1.control
      (WordHashCommonBackendControlRefresh.reference destination
        (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical)) ∧
    Cache dataWidth (keepAcrossRefresh dataWidth destination state ready).1.control.bank.bank.backend ∧
    (keepAcrossRefresh dataWidth destination state ready).2≤24+(206+
      (474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)) :=
  WordHashCommonBackendControlRefresh.fromBoot_correct_cost dataWidth destination state.control ready physical h cache

end DynamicLexBFS.WordHashCommonBackendControlLimit
