module
public import WordHashCommonBackendControlRefreshStage
public import WordHashCommonBackendPayloadFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendControlRefresh
open WordHashCommonBackendControlState (State Rep value)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)

theorem incoming_address (dataWidth : Nat) (state : WordHashCommonBackendIngress.State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.backend) :
    (WordHashCommonBackendIncomingBuild.build dataWidth state ready).1.val.backend.extra .address=state.backend.extra .address :=
  WordHashCommonBackendIncomingBuild.profile_address dataWidth WordHashCommonBackendIngress.sources state

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendControlRefreshStage.profile
  WordHashCommonBackendIncomingBuild.build
  WordHashCommonBackendIncomingBuild.profile
  WordHashCommonBackendBankFront.front

def Ready (dataWidth : Nat) (state : State dataWidth) : Prop :=
  Cache dataWidth state.bank.bank.backend ∧ ∃ physical,Rep state physical

structure PreparedData (bankType wordType : Type) where
  bank : bankType
  depth : wordType
  counters : WordHashCommonBackendControlState.Counter→wordType

abbrev Prepared (dataWidth : Nat) := PreparedData (WordHashCommonBackendBankState.Live dataWidth)
  (WordHashLookupPacket.Word (WordHashCommonLayout.width
    (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget)))

def Prepared.val {dataWidth : Nat} (prepared : Prepared dataWidth) : State dataWidth :=
  ⟨⟨prepared.bank.val,prepared.depth⟩,prepared.counters⟩

set_option diagnostics true in
def prepareBank (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) :
    WordHashCommonBackendBankState.Live dataWidth×Nat :=
  let staged:=WordHashCommonBackendControlRefreshStage.profile dataWidth destination state
  let stagedReady : WordHashCommonBackendCore.Ready dataWidth staged.1.bank.bank.backend := by
    obtain ⟨cache,physical,h⟩:=ready
    have hp:=WordHashCommonBackendControlRefreshStage.profile_refines dataWidth destination state physical h cache
    exact ⟨hp.2.1,(WordHashCommonBackendControlRefreshStage.reference destination physical).core,hp.1.1⟩
  let built:=WordHashCommonBackendIncomingBuild.profile dataWidth WordHashCommonBackendIngress.sources staged.1.bank.bank
  let valid : WordHashCommonBackendBankState.Ready dataWidth built.1 := by
    obtain ⟨cache,physical,h⟩:=stagedReady
    have hp:=WordHashCommonBackendIncomingBuild.initialized_refines dataWidth staged.1.bank.bank physical h cache
    exact ⟨hp.2.1,physical,WordHashCommonBackendIncomingBuild.input physical,hp.1,hp.2.2.1⟩
  (⟨built.1,valid⟩,staged.2+built.2)

def prepare (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) :
    Prepared dataWidth×Nat :=
  (⟨(prepareBank dataWidth destination state ready).1,state.bank.depth,state.counters⟩,
    (prepareBank dataWidth destination state ready).2)

theorem prepare_view (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) :
    (prepare dataWidth destination state ready).1.val=
      ⟨⟨(prepareBank dataWidth destination state ready).1.val,state.bank.depth⟩,state.counters⟩ := rfl

theorem prepare_refines (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    Rep (prepare dataWidth destination state ready).1.val (WordHashCommonBackendControlRefreshStage.reference destination physical) ∧
    WordHashCommonBackendIngress.InputRep (prepare dataWidth destination state ready).1.val.bank.bank
      (WordHashCommonBackendControlRefreshStage.input destination physical) ∧
    (prepare dataWidth destination state ready).2≤206 := by
  have hp:=WordHashCommonBackendControlRefreshStage.profile_refines dataWidth destination state physical h cache
  have hb:=WordHashCommonBackendIncomingBuild.initialized_refines dataWidth
    (WordHashCommonBackendControlRefreshStage.profile dataWidth destination state).1.bank.bank
    (WordHashCommonBackendControlRefreshStage.reference destination physical).core hp.1.1 hp.2.1
  have hi:=hb.2.2.1
  rw [WordHashCommonBackendControlRefreshStage.reference_input] at hi
  have counters:=hp.1.2
  rw [(WordHashCommonBackendControlRefreshStage.profile_preserves dataWidth destination state).2.2.1] at counters
  exact ⟨⟨hb.1,counters⟩,hi,Nat.add_le_add hp.2.2 hb.2.2.2⟩

theorem prepare_depth (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) :
    (prepare dataWidth destination state ready).1.val.bank.depth=state.bank.depth := by
  rfl

theorem prepare_counters (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) :
    (prepare dataWidth destination state ready).1.val.counters=state.counters := by
  rfl

theorem prepare_address (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) :
    (prepare dataWidth destination state ready).1.val.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  rw [prepare_view]
  have hp:=WordHashCommonBackendControlRefreshStage.profile_preserves dataWidth destination state
  have hb:=WordHashCommonBackendIncomingBuild.profile_address dataWidth WordHashCommonBackendIngress.sources
    (WordHashCommonBackendControlRefreshStage.profile dataWidth destination state).1.bank.bank
  exact hb.trans hp.2.2.2

theorem prepare_preserves (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) :
    (prepare dataWidth destination state ready).1.val.bank.depth=state.bank.depth ∧
    (prepare dataWidth destination state ready).1.val.counters=state.counters ∧
    (prepare dataWidth destination state ready).1.val.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  exact ⟨prepare_depth dataWidth destination state ready,prepare_counters dataWidth destination state ready,
    prepare_address dataWidth destination state ready⟩

attribute [local irreducible] prepare

def bankLive {dataWidth : Nat} (prepared : Prepared dataWidth) : WordHashCommonBackendBankState.Live dataWidth :=
  prepared.bank

def assemblePrepared (dataWidth : Nat) (prepared : Prepared dataWidth×Nat)
    (refreshed : WordHashCommonBackendIngress.State dataWidth×Nat) : State dataWidth×Nat :=
  (⟨⟨refreshed.1,prepared.1.depth⟩,prepared.1.counters⟩,prepared.2+refreshed.2)

theorem assemble_depth (dataWidth : Nat) (prepared : Prepared dataWidth×Nat)
    (refreshed : WordHashCommonBackendIngress.State dataWidth×Nat) :
    (assemblePrepared dataWidth prepared refreshed).1.bank.depth=prepared.1.val.bank.depth := rfl

def runPrepared (dataWidth : Nat) (destination : Bool) (prepared : Prepared dataWidth×Nat) : State dataWidth×Nat :=
  assemblePrepared dataWidth prepared
    (WordHashCommonBackendBankFront.front dataWidth destination true (bankLive prepared.1).val)

theorem runPrepared_view (dataWidth : Nat) (destination : Bool) (prepared : Prepared dataWidth×Nat) :
    (runPrepared dataWidth destination prepared).1=
      ⟨⟨(WordHashCommonBackendBankFront.front dataWidth destination true (bankLive prepared.1).val).1,
        prepared.1.depth⟩,prepared.1.counters⟩ := rfl

def run (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) : State dataWidth×Nat :=
  runPrepared dataWidth destination (prepare dataWidth destination state ready)

def reference {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashPhysicalControl.State dataWidth :=
  {physical with
    core:=WordHashPhysicalBank.refresh (WordHashCommonBackendControlInit.frame physical.core) destination
      (value physical (headCounter destination)) (value physical (liveCounter destination))
      (WordHashCommonBackendArgumentStage.scratch physical.core) physical.core}

theorem prepared_correct_cost (dataWidth : Nat) (destination : Bool) (prepared : Prepared dataWidth×Nat)
    (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep prepared.1.val (WordHashCommonBackendControlRefreshStage.reference destination physical))
    (hi : WordHashCommonBackendIngress.InputRep prepared.1.val.bank.bank
      (WordHashCommonBackendControlRefreshStage.input destination physical))
    (chargeBound : Nat) (hc : prepared.2≤chargeBound) :
    Rep (runPrepared dataWidth destination prepared).1 (reference destination physical) ∧
    Cache dataWidth (runPrepared dataWidth destination prepared).1.bank.bank.backend ∧
    (runPrepared dataWidth destination prepared).2≤chargeBound+
      (474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance) := by
  have hf:=WordHashCommonBackendBankFront.front_refines dataWidth destination true (bankLive prepared.1).val
    (WordHashCommonBackendControlRefreshStage.input destination physical)
    (WordHashCommonBackendControlRefreshStage.reference destination physical).core h.1 (bankLive prepared.1).property.1 hi
  rw [WordHashCommonBackendControlRefreshStage.refresh_erasure] at hf
  refine ⟨⟨hf.1,?_⟩,hf.2.1,Nat.add_le_add hc hf.2.2⟩
  intro counter
  cases counter <;> exact h.2 _

theorem prepared_depth (dataWidth : Nat) (destination : Bool) (prepared : Prepared dataWidth×Nat) :
    (runPrepared dataWidth destination prepared).1.bank.depth=prepared.1.val.bank.depth := by
  exact assemble_depth dataWidth prepared
    (WordHashCommonBackendBankFront.front dataWidth destination true (bankLive prepared.1).val)

theorem prepared_counters (dataWidth : Nat) (destination : Bool) (prepared : Prepared dataWidth×Nat) :
    (runPrepared dataWidth destination prepared).1.counters=prepared.1.val.counters := by
  rfl

theorem prepared_address (dataWidth : Nat) (destination : Bool) (prepared : Prepared dataWidth×Nat) :
    (runPrepared dataWidth destination prepared).1.bank.bank.backend.extra .address=prepared.1.val.bank.bank.backend.extra .address := by
  rw [runPrepared_view]
  exact WordHashCommonBackendPayloadFrame.front_address dataWidth destination true (bankLive prepared.1).val

theorem prepared_preserves (dataWidth : Nat) (destination : Bool) (prepared : Prepared dataWidth×Nat) :
    (runPrepared dataWidth destination prepared).1.bank.depth=prepared.1.val.bank.depth ∧
    (runPrepared dataWidth destination prepared).1.counters=prepared.1.val.counters ∧
    (runPrepared dataWidth destination prepared).1.bank.bank.backend.extra .address=prepared.1.val.bank.bank.backend.extra .address := by
  exact ⟨prepared_depth dataWidth destination prepared,prepared_counters dataWidth destination prepared,
    prepared_address dataWidth destination prepared⟩

theorem run_correct_cost (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    Rep (run dataWidth destination state ready).1 (reference destination physical) ∧
    Cache dataWidth (run dataWidth destination state ready).1.bank.bank.backend ∧
    (run dataWidth destination state ready).2≤206+
      (474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance) := by
  have hp:=prepare_refines dataWidth destination state ready physical h cache
  exact prepared_correct_cost dataWidth destination (prepare dataWidth destination state ready) physical hp.1 hp.2.1 206 hp.2.2

theorem run_preserves (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) :
    (run dataWidth destination state ready).1.bank.depth=state.bank.depth ∧
    (run dataWidth destination state ready).1.counters=state.counters ∧
    (run dataWidth destination state ready).1.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  have hp:=prepare_preserves dataWidth destination state ready
  have hf:=prepared_preserves dataWidth destination (prepare dataWidth destination state ready)
  exact ⟨hf.1.trans hp.1,hf.2.1.trans hp.2.1,hf.2.2.trans hp.2.2⟩

theorem run_ready (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (run dataWidth destination state ready).1 := by
  obtain ⟨cache,physical,h⟩:=ready
  have hp:=run_correct_cost dataWidth destination state ⟨cache,physical,h⟩ physical h cache
  exact ⟨hp.2.1,reference destination physical,hp.1⟩

attribute [local irreducible] run

def fromBoot (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.bank.bank.backend) : State dataWidth×Nat :=
  let booted:=WordHashCommonBackendControlInit.boot dataWidth state
  let valid : Ready dataWidth booted.1 := by
    obtain ⟨cache,physical,h⟩:=ready
    have hp:=WordHashCommonBackendControlInit.initialize_refines dataWidth state physical h cache
    exact ⟨hp.2.1,WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical,hp.1⟩
  let result:=run dataWidth destination booted.1 valid
  (result.1,booted.2+result.2)

theorem fromBoot_correct_cost (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.bank.bank.backend)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.bank.bank.backend physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    Rep (fromBoot dataWidth destination state ready).1
      (reference destination (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical)) ∧
    Cache dataWidth (fromBoot dataWidth destination state ready).1.bank.bank.backend ∧
    (fromBoot dataWidth destination state ready).2≤24+(206+
      (474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)) := by
  have hb:=WordHashCommonBackendControlInit.initialize_refines dataWidth state physical h cache
  have valid : Ready dataWidth (WordHashCommonBackendControlInit.boot dataWidth state).1 :=
    ⟨hb.2.1,WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical,hb.1⟩
  have hr:=run_correct_cost dataWidth destination (WordHashCommonBackendControlInit.boot dataWidth state).1 valid
    (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical) hb.1 hb.2.1
  exact ⟨hr.1,hr.2.1,Nat.add_le_add hb.2.2 hr.2.2⟩

theorem fromBoot_preserves (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.bank.bank.backend) :
    (fromBoot dataWidth destination state ready).1.bank.depth=state.bank.depth ∧
    (fromBoot dataWidth destination state ready).1.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  have hb:=WordHashCommonBackendControlInit.initialize_preserves dataWidth state
  have valid : Ready dataWidth (WordHashCommonBackendControlInit.boot dataWidth state).1 := by
    obtain ⟨cache,physical,h⟩:=ready
    have hp:=WordHashCommonBackendControlInit.initialize_refines dataWidth state physical h cache
    exact ⟨hp.2.1,WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical,hp.1⟩
  have hr:=run_preserves dataWidth destination (WordHashCommonBackendControlInit.boot dataWidth state).1 valid
  exact ⟨hr.1.trans hb.1,hr.2.2.trans hb.2.2⟩

end DynamicLexBFS.WordHashCommonBackendControlRefresh
