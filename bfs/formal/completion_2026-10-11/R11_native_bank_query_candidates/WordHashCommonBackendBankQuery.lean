import WordHashCommonBackendBankLiveFront
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBankQuery
open WordHashLookupPacket (Word word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendBankState (Live)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendIngress (InputRep)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendLookup.factor

theorem budget_sum (allowance factor work : Nat) :
    ((474+allowance+allowance)+57)+(allowance+30+factor*work)+allowance=
      4*allowance+561+factor*work := by omega

def runPrepared (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) : Live dataWidth :=
  (WordHashCommonBackendBankState.call dataWidth (.caller .bankReturn)
    (WordHashCommonBackendBankState.lookupRun dataWidth base prepared.1 hword)).1

def profilePrepared (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let searched:=WordHashCommonBackendBankState.lookup dataWidth base prepared.1 hword
  let returned:=WordHashCommonBackendBankState.call dataWidth (.caller .bankReturn) searched.1
  (returned.1,prepared.2+searched.2+returned.2)

theorem prepared_erasure (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat) (hword : 7<2^dataWidth) :
    runPrepared dataWidth base prepared hword=(profilePrepared dataWidth base prepared hword).1 := by
  unfold runPrepared profilePrepared
  rw [WordHashCommonBackendBankState.lookup_erasure]

theorem prepared_correct_cost (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth prepared.1.val.backend physical)
    (budget : Nat) (hc : prepared.2≤budget) :
    CoreRep dataWidth (runPrepared dataWidth base prepared hword).val.backend
      (WordHashPhysicalBank.returned (WordHashPhysicalKernels.query base.val physical)) ∧
    (profilePrepared dataWidth base prepared hword).2≤budget+
      (WordHashCommonROMNativeCall.allowance+30+WordHashCommonBackendLookup.factor*
        (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val physical).store).2)+
      WordHashCommonROMNativeCall.allowance := by
  have hs:=WordHashCommonBackendBankState.lookup_refines dataWidth base prepared.1 hword physical h
  have hr:=WordHashCommonBackendBankState.caller_refines dataWidth .bankReturn _ _ hs.1
  rw [prepared_erasure]
  exact ⟨hr.1,Nat.add_le_add (Nat.add_le_add hc hs.2) hr.2⟩

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth)
    (hword : 7<2^dataWidth) : Live dataWidth :=
  runPrepared dataWidth base (WordHashCommonBackendBankLiveFront.hashed dataWidth destination .value state) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth)
    (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  profilePrepared dataWidth base (WordHashCommonBackendBankLiveFront.hashed dataWidth destination .value state) hword

theorem run_erasure (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    run dataWidth base destination state hword=(profile dataWidth base destination state hword).1 :=
  prepared_erasure dataWidth base _ hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical)
    (hi : InputRep state.val (WordHashMaterializedSetup.source limit frame physical.store.heap scratch
      (WordHashControlFrames.live frame destination) key (word dataWidth 0))) :
    CoreRep dataWidth (run dataWidth base destination state hword).val.backend
      (WordHashPhysicalBank.query base.val limit frame destination scratch key physical) ∧
    (profile dataWidth base destination state hword).2≤((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57)+
      (WordHashCommonROMNativeCall.allowance+30+WordHashCommonBackendLookup.factor*
        (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
          (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination)
            key (word dataWidth 0) .value physical)).store).2)+WordHashCommonROMNativeCall.allowance := by
  have hp:=WordHashCommonBackendBankLiveFront.hashed_refines dataWidth limit frame destination scratch
    (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value state physical h hi
  exact prepared_correct_cost dataWidth base (WordHashCommonBackendBankLiveFront.hashed dataWidth destination .value state) hword
    (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination)
      key (word dataWidth 0) .value physical) hp.1
    ((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57) hp.2

end DynamicLexBFS.WordHashCommonBackendBankQuery
