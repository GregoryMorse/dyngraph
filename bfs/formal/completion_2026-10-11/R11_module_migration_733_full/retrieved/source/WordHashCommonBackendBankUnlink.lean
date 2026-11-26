module
public import WordHashCommonBackendBankUnlinkLoop
public import WordHashCommonBackendBankLiveFront

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBankUnlink
open WordHashLookupPacket (Word word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendBankDepth (Live bankLive liftBank)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendIngress (InputRep)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendUnlink.factor

theorem budget_sum (allowance factor visits : Nat) :
    ((474+allowance+allowance)+57)+
      (2+((allowance+240)+(factor*visits+2)+(allowance+392)))+allowance=
      5*allowance+1167+factor*visits := by omega

def start (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) : Live dataWidth × Nat :=
  liftBank dataWidth state (WordHashCommonBackendBankLiveFront.hashed dataWidth destination .value (bankLive state))

theorem start_refines (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.bank.backend physical)
    (hi : InputRep state.val.bank (WordHashMaterializedSetup.source limit frame physical.store.heap scratch
      (WordHashControlFrames.live frame destination) key (word dataWidth 0))) :
    CoreRep dataWidth (start dataWidth destination state).1.val.bank.backend
      (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination)
        key (word dataWidth 0) .value physical) ∧
    (start dataWidth destination state).2≤(474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57 := by
  have hp:=WordHashCommonBackendBankLiveFront.hashed_refines dataWidth limit frame destination scratch
    (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value (bankLive state) physical h hi
  exact WordHashCommonBackendBankDepth.lift_bank_refines dataWidth state _ _ hp.1 _ hp.2

def returned (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Nat :=
  liftBank dataWidth state (WordHashCommonBackendBankState.call dataWidth (.caller .bankReturn) (bankLive state))

theorem returned_refines (dataWidth : Nat) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.bank.backend physical) :
    CoreRep dataWidth (returned dataWidth state).1.val.bank.backend (WordHashPhysicalBank.returned physical) ∧
    (returned dataWidth state).2≤WordHashCommonROMNativeCall.allowance := by
  have hp:=WordHashCommonBackendBankState.caller_refines dataWidth .bankReturn (bankLive state) physical h
  exact WordHashCommonBackendBankDepth.lift_bank_refines dataWidth state _ _ hp.1 _ hp.2

theorem returned_depth (dataWidth : Nat) (state : Live dataWidth) :
    (returned dataWidth state).1.val.depth=state.val.depth := rfl

def runPrepared (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) : Live dataWidth :=
  (returned dataWidth (WordHashCommonBackendBankUnlinkLoop.run dataWidth base prepared.1 hword)).1

def profilePrepared (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let unlinked:=WordHashCommonBackendBankUnlinkLoop.profile dataWidth base prepared.1 hword
  let finished:=returned dataWidth unlinked.1
  (finished.1,prepared.2+unlinked.2+finished.2)

theorem prepared_erasure (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat) (hword : 7<2^dataWidth) :
    runPrepared dataWidth base prepared hword=(profilePrepared dataWidth base prepared hword).1 := by
  unfold runPrepared profilePrepared
  rw [WordHashCommonBackendBankUnlinkLoop.run_erasure]

theorem prepared_correct_cost (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth prepared.1.val.bank.backend physical)
    (frontBound : Nat) (hc : prepared.2≤frontBound) :
    CoreRep dataWidth (runPrepared dataWidth base prepared hword).val.bank.backend
      (WordHashPhysicalBank.returned (WordHashPhysicalKernels.unlinkChain base.val physical)) ∧
    (runPrepared dataWidth base prepared hword).val.depth=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (profilePrepared dataWidth base prepared hword).2≤frontBound+
      (2+((WordHashCommonROMNativeCall.allowance+240)+
        (WordHashCommonBackendUnlink.factor*WordHashUnlinkMachine.visits base.val
          (WordHashCommonBackendUnlinkEdges.prefixExpected base physical)+2)+
        (WordHashCommonROMNativeCall.allowance+392)))+WordHashCommonROMNativeCall.allowance := by
  have hs:=WordHashCommonBackendBankUnlinkLoop.run_correct_cost dataWidth base prepared.1 hword physical h
  rw [WordHashCommonBackendBankUnlinkLoop.run_erasure] at hs
  have hr:=returned_refines dataWidth _ _ hs.1
  rw [prepared_erasure]
  exact ⟨hr.1,(returned_depth dataWidth _).trans hs.2.1,Nat.add_le_add (Nat.add_le_add hc hs.2.2) hr.2⟩

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  runPrepared dataWidth base (start dataWidth destination state) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  profilePrepared dataWidth base (start dataWidth destination state) hword

theorem run_erasure (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    run dataWidth base destination state hword=(profile dataWidth base destination state hword).1 := prepared_erasure dataWidth base _ hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.bank.backend physical)
    (hi : InputRep state.val.bank (WordHashMaterializedSetup.source limit frame physical.store.heap scratch
      (WordHashControlFrames.live frame destination) key (word dataWidth 0))) :
    CoreRep dataWidth (run dataWidth base destination state hword).val.bank.backend
      (WordHashPhysicalBank.unlink base.val limit frame destination scratch key physical) ∧
    (run dataWidth base destination state hword).val.depth=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (profile dataWidth base destination state hword).2≤((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57)+
      (2+((WordHashCommonROMNativeCall.allowance+240)+
        (WordHashCommonBackendUnlink.factor*WordHashUnlinkMachine.visits base.val
          (WordHashCommonBackendUnlinkEdges.prefixExpected base
            (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination)
              key (word dataWidth 0) .value physical))+2)+
        (WordHashCommonROMNativeCall.allowance+392)))+WordHashCommonROMNativeCall.allowance := by
  have hp:=start_refines dataWidth limit frame destination scratch key state physical h hi
  exact prepared_correct_cost dataWidth base (start dataWidth destination state) hword
    (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination)
      key (word dataWidth 0) .value physical) hp.1
    ((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57) hp.2

end DynamicLexBFS.WordHashCommonBackendBankUnlink
