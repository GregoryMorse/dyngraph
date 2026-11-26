module
public import WordHashCommonBackendBankPutCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBankPut
open WordHashLookupPacket (Word word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendBankState (Live)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendIngress (InputRep)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendLookup.factor

def profilePrepared (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let changed:=WordHashCommonBackendBankPutCore.profile dataWidth base prepared.1 hword
  let returned:=WordHashCommonBackendBankState.call dataWidth (.caller .bankReturn) changed.1
  (returned.1,prepared.2+changed.2+returned.2)

def runPrepared (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) : Live dataWidth :=
  (WordHashCommonBackendBankState.call dataWidth (.caller .bankReturn)
    (WordHashCommonBackendBankPutCore.run dataWidth base prepared.1 hword)).1

theorem prepared_erasure (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) :
    runPrepared dataWidth base prepared hword=(profilePrepared dataWidth base prepared hword).1 := by
  simp only [runPrepared,profilePrepared,WordHashCommonBackendBankPutCore.run_erasure]

theorem prepared_correct_cost (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth prepared.1.val.backend physical) (chargeBound : Nat) (hc : prepared.2≤chargeBound) :
    CoreRep dataWidth (runPrepared dataWidth base prepared hword).val.backend
      (WordHashPhysicalBank.returned (WordHashPhysicalKernels.put base.val physical)) ∧
    (profilePrepared dataWidth base prepared hword).2≤chargeBound+
      WordHashCommonBackendBankPutCore.charge base physical+WordHashCommonROMNativeCall.allowance := by
  have hp:=WordHashCommonBackendBankPutCore.run_correct_cost dataWidth base prepared.1 hword physical h
  have hr:=WordHashCommonBackendBankState.caller_refines dataWidth .bankReturn _ _ hp.1
  rw [WordHashCommonBackendBankPutCore.run_erasure] at hr
  rw [prepared_erasure]
  exact ⟨hr.1,Nat.add_le_add (Nat.add_le_add hc hp.2) hr.2⟩

def prepare (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) : Live dataWidth × Nat :=
  let hashed:=WordHashCommonBackendBankLiveFront.hashed dataWidth destination .value state
  let installed:=WordHashCommonBackendPayload.install dataWidth hashed.1
  (installed.1,hashed.2+installed.2)

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth)
    (hword : 7<2^dataWidth) : Live dataWidth :=
  runPrepared dataWidth base (prepare dataWidth destination state) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth)
    (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  profilePrepared dataWidth base (prepare dataWidth destination state) hword

theorem run_erasure (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth)
    (hword : 7<2^dataWidth) :
    run dataWidth base destination state hword=(profile dataWidth base destination state hword).1 :=
  prepared_erasure dataWidth base _ hword

theorem run_correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key value : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical)
    (hi : InputRep state.val (WordHashMaterializedSetup.source limit frame physical.store.heap scratch
      (WordHashControlFrames.live frame destination) key (word dataWidth 0)))
    (payload : state.val.backend.extra .address=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) value) :
    CoreRep dataWidth (run dataWidth base destination state hword).val.backend
      (WordHashPhysicalBank.put base.val limit frame destination scratch key value physical) ∧
    (profile dataWidth base destination state hword).2≤
      (((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57)+7)+
      WordHashCommonBackendBankPutCore.charge base
        (WordHashPhysicalCaller.write (.argument .live) value
          (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination)
            key (word dataWidth 0) .value physical))+WordHashCommonROMNativeCall.allowance := by
  have hh:=WordHashCommonBackendBankLiveFront.hashed_refines dataWidth limit frame destination scratch
    (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value state physical h hi
  have savedPayload : (WordHashCommonBackendBankLiveFront.hashed dataWidth destination .value state).1.val.backend.extra .address=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) value :=
    (WordHashCommonBackendPayloadFrame.live_hashed_address dataWidth destination .value state).trans payload
  have hp:=WordHashCommonBackendPayload.install_refines dataWidth _ _ value hh.1 savedPayload
  exact prepared_correct_cost dataWidth base (prepare dataWidth destination state) hword _ hp.1 _ (Nat.add_le_add hh.2 hp.2)

end DynamicLexBFS.WordHashCommonBackendBankPut
