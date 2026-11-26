module
public import WordHashCommonBackendStagingErasure
public import WordHashCommonBackendBankPut

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendPutCall
open WordHashLookupPacket (Word word Packet)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendBankState (Live)
open WordHashCommonBackendArgumentStage (frame scratch limit key)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendLookup.factor

def runPrepared (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendBankPut.run dataWidth base destination prepared.1 hword

def profilePrepared (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let result:=WordHashCommonBackendBankPut.profile dataWidth base destination prepared.1 hword
  (result.1,prepared.2+result.2)

theorem prepared_erasure (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (prepared : Live dataWidth × Nat)
    (hword : 7<2^dataWidth) :
    runPrepared dataWidth base destination prepared hword=(profilePrepared dataWidth base destination prepared hword).1 :=
  WordHashCommonBackendBankPut.run_erasure dataWidth base destination prepared.1 hword

def bodyCharge {dataWidth : Nat} (base : Word dataWidth) (callLimit : Word dataWidth)
    (callFrame : WordHashFlatControl.Frame dataWidth) (destination : Bool) (callScratch : Packet dataWidth)
    (callKey value : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) : Nat :=
  (((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57)+7)+
    WordHashCommonBackendBankPutCore.charge base
      (WordHashPhysicalCaller.write (.argument .live) value
        (WordHashPhysicalBank.hashed callLimit callFrame destination callScratch
          (WordHashControlFrames.live callFrame destination) callKey (word dataWidth 0) .value physical))+
    WordHashCommonROMNativeCall.allowance

theorem prepared_correct_cost (dataWidth : Nat) (base callLimit : Word dataWidth)
    (callFrame : WordHashFlatControl.Frame dataWidth) (destination : Bool) (callScratch : Packet dataWidth)
    (callKey value : Word dataWidth) (prepared : Live dataWidth × Nat) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth prepared.1.val.backend physical)
    (hi : WordHashCommonBackendIngress.InputRep prepared.1.val
      (WordHashMaterializedSetup.source callLimit callFrame physical.store.heap callScratch
        (WordHashControlFrames.live callFrame destination) callKey (word dataWidth 0)))
    (payload : prepared.1.val.backend.extra .address=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) value)
    (chargeBound : Nat) (hc : prepared.2≤chargeBound) :
    CoreRep dataWidth (runPrepared dataWidth base destination prepared hword).val.backend
      (WordHashPhysicalBank.put base.val callLimit callFrame destination callScratch callKey value physical) ∧
    (profilePrepared dataWidth base destination prepared hword).2≤
      chargeBound+bodyCharge base callLimit callFrame destination callScratch callKey value physical := by
  have hp:=WordHashCommonBackendBankPut.run_correct_cost dataWidth base callLimit callFrame destination callScratch callKey value
    prepared.1 hword physical h hi payload
  rw [WordHashCommonBackendBankPut.run_erasure] at hp
  rw [prepared_erasure]
  exact ⟨hp.1,Nat.add_le_add hc hp.2⟩

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : WordHashCommonBackendIngress.State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.backend) (hword : 7<2^dataWidth) : Live dataWidth :=
  runPrepared dataWidth base destination (WordHashCommonBackendArgumentStage.build dataWidth destination state ready) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : WordHashCommonBackendIngress.State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.backend) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  profilePrepared dataWidth base destination (WordHashCommonBackendArgumentStage.build dataWidth destination state ready) hword

theorem run_erasure (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : WordHashCommonBackendIngress.State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.backend) (hword : 7<2^dataWidth) :
    run dataWidth base destination state ready hword=(profile dataWidth base destination state ready hword).1 :=
  prepared_erasure dataWidth base destination _ hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : WordHashCommonBackendIngress.State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.backend) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.backend physical) (cache : Cache dataWidth state.backend)
    (value : Word dataWidth) (payload : state.backend.extra .address=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) value) :
    CoreRep dataWidth (run dataWidth base destination state ready hword).val.backend
      (WordHashPhysicalBank.put base.val (limit physical) (frame physical) destination (scratch physical) (key physical) value physical) ∧
    (profile dataWidth base destination state ready hword).2≤204+
      bodyCharge base (limit physical) (frame physical) destination (scratch physical) (key physical) value physical := by
  have hp:=WordHashCommonBackendArgumentStage.build_refines dataWidth destination state ready physical h cache
  have hv : (WordHashCommonBackendArgumentStage.build dataWidth destination state ready).1.val.backend.extra .address=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) value :=
    hp.2.2.1.trans payload
  have hq:=prepared_correct_cost dataWidth base (limit physical) (frame physical) destination (scratch physical) (key physical) value
    (WordHashCommonBackendArgumentStage.build dataWidth destination state ready) hword
    (WordHashCommonBackendArgumentStage.reference destination physical) hp.1 hp.2.1 hv 204 hp.2.2.2
  simp only [bodyCharge,WordHashCommonBackendStagingErasure.put_reference,
    WordHashCommonBackendStagingErasure.hashed_reference] at hq
  exact hq

end DynamicLexBFS.WordHashCommonBackendPutCall
