module
public import WordHashCommonBackendStagingErasure
public import WordHashCommonBackendBankUnlink

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkCall
open WordHashLookupPacket (Word word Packet)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendBankDepth (Live State)
open WordHashCommonBackendArgumentStage (frame scratch limit key)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendUnlink.factor

def prepare (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.bank.backend) : Live dataWidth × Nat :=
  let built:=WordHashCommonBackendArgumentStage.build dataWidth destination state.bank ready
  (⟨{state with bank:=built.1.val},built.1.property⟩,built.2)

theorem prepare_refines (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.bank.backend)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.bank.backend physical)
    (cache : Cache dataWidth state.bank.backend) :
    CoreRep dataWidth (prepare dataWidth destination state ready).1.val.bank.backend
      (WordHashCommonBackendArgumentStage.reference destination physical) ∧
    WordHashCommonBackendIngress.InputRep (prepare dataWidth destination state ready).1.val.bank
      (WordHashCommonBackendArgumentStage.callInput destination physical) ∧
    (prepare dataWidth destination state ready).2≤204 := by
  have hp:=WordHashCommonBackendArgumentStage.build_refines dataWidth destination state.bank ready physical h cache
  exact ⟨hp.1,hp.2.1,hp.2.2.2⟩

theorem prepare_depth (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.bank.backend) :
    (prepare dataWidth destination state ready).1.val.depth=state.depth := rfl

def runPrepared (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendBankUnlink.run dataWidth base destination prepared.1 hword

def profilePrepared (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let result:=WordHashCommonBackendBankUnlink.profile dataWidth base destination prepared.1 hword
  (result.1,prepared.2+result.2)

theorem prepared_erasure (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) :
    runPrepared dataWidth base destination prepared hword=(profilePrepared dataWidth base destination prepared hword).1 :=
  WordHashCommonBackendBankUnlink.run_erasure dataWidth base destination prepared.1 hword

def bodyCharge {dataWidth : Nat} (base : Word dataWidth) (callLimit : Word dataWidth)
    (callFrame : WordHashFlatControl.Frame dataWidth) (destination : Bool) (callScratch : Packet dataWidth)
    (callKey : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) : Nat :=
  ((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57)+
    (2+((WordHashCommonROMNativeCall.allowance+240)+
      (WordHashCommonBackendUnlink.factor*WordHashUnlinkMachine.visits base.val
        (WordHashCommonBackendUnlinkEdges.prefixExpected base
          (WordHashPhysicalBank.hashed callLimit callFrame destination callScratch
            (WordHashControlFrames.live callFrame destination) callKey (word dataWidth 0) .value physical))+2)+
      (WordHashCommonROMNativeCall.allowance+392)))+WordHashCommonROMNativeCall.allowance

theorem prepared_correct_cost (dataWidth : Nat) (base callLimit : Word dataWidth)
    (callFrame : WordHashFlatControl.Frame dataWidth) (destination : Bool) (callScratch : Packet dataWidth)
    (callKey : Word dataWidth) (prepared : Live dataWidth × Nat) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth prepared.1.val.bank.backend physical)
    (hi : WordHashCommonBackendIngress.InputRep prepared.1.val.bank
      (WordHashMaterializedSetup.source callLimit callFrame physical.store.heap callScratch
        (WordHashControlFrames.live callFrame destination) callKey (word dataWidth 0)))
    (chargeBound : Nat) (hc : prepared.2≤chargeBound) :
    CoreRep dataWidth (runPrepared dataWidth base destination prepared hword).val.bank.backend
      (WordHashPhysicalBank.unlink base.val callLimit callFrame destination callScratch callKey physical) ∧
    (runPrepared dataWidth base destination prepared hword).val.depth=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (profilePrepared dataWidth base destination prepared hword).2≤
      chargeBound+bodyCharge base callLimit callFrame destination callScratch callKey physical := by
  have hp:=WordHashCommonBackendBankUnlink.run_correct_cost dataWidth base callLimit callFrame destination callScratch callKey
    prepared.1 hword physical h hi
  rw [WordHashCommonBackendBankUnlink.run_erasure] at hp
  rw [prepared_erasure]
  exact ⟨hp.1,hp.2.1,Nat.add_le_add hc hp.2.2⟩

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.bank.backend) (hword : 7<2^dataWidth) : Live dataWidth :=
  runPrepared dataWidth base destination (prepare dataWidth destination state ready) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.bank.backend) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  profilePrepared dataWidth base destination (prepare dataWidth destination state ready) hword

theorem run_erasure (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.bank.backend) (hword : 7<2^dataWidth) :
    run dataWidth base destination state ready hword=(profile dataWidth base destination state ready hword).1 :=
  prepared_erasure dataWidth base destination _ hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.bank.backend) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.bank.backend physical) (cache : Cache dataWidth state.bank.backend) :
    CoreRep dataWidth (run dataWidth base destination state ready hword).val.bank.backend
      (WordHashPhysicalBank.unlink base.val (limit physical) (frame physical) destination (scratch physical) (key physical) physical) ∧
    (run dataWidth base destination state ready hword).val.depth=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (profile dataWidth base destination state ready hword).2≤204+
      bodyCharge base (limit physical) (frame physical) destination (scratch physical) (key physical) physical := by
  have hp:=prepare_refines dataWidth destination state ready physical h cache
  have hq:=prepared_correct_cost dataWidth base (limit physical) (frame physical) destination (scratch physical) (key physical)
    (prepare dataWidth destination state ready) hword (WordHashCommonBackendArgumentStage.reference destination physical)
    hp.1 hp.2.1 204 hp.2.2
  simp only [bodyCharge,WordHashCommonBackendStagingErasure.unlink_reference,
    WordHashCommonBackendStagingErasure.hashed_reference] at hq
  exact hq

end DynamicLexBFS.WordHashCommonBackendUnlinkCall
