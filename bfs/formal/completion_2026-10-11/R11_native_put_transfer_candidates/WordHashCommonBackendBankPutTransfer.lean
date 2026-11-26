import WordHashCommonBackendPutTransfer
import WordHashCommonBackendBankPut
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBankPutTransfer
open WordHashLookupPacket (Word word Packet)
open WordHashCommonBackendCore (CoreRep)
open WordHashPhysicalStack (Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashCommonBackendBankState (Live)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendPutTransfer.coreFactor WordHashCommonBackendLookup.factor

theorem prepared_logical_charge (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : Rep base.val capacity logical physical)
    (prepared : Live dataWidth × Nat) (hn : CoreRep dataWidth prepared.1.val.backend physical)
    (chargeBound : Nat) (hp : prepared.2≤chargeBound)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth) :
    (WordHashCommonBackendBankPut.profilePrepared dataWidth base prepared hword).2≤chargeBound+
      WordHashCommonBackendPutTransfer.coreFactor*(WordHashInteriorKernelCost.putStoredProfile logical).2+
      WordHashCommonROMNativeCall.allowance := by
  have hq:=WordHashCommonBackendPutTransfer.core_logical_charge dataWidth base capacity start cap initialized live
    logical physical h prepared.1 hn hw hc hb hf hword
  have hs:=WordHashCommonBackendBankPutCore.run_correct_cost dataWidth base prepared.1 hword physical hn
  have hr:=WordHashCommonBackendBankState.caller_refines dataWidth .bankReturn _ _ hs.1
  rw [WordHashCommonBackendBankPutCore.run_erasure] at hr
  exact Nat.add_le_add (Nat.add_le_add hp hq) hr.2

def bankFactor : Nat := (((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57)+7)+
  WordHashCommonBackendPutTransfer.coreFactor+WordHashCommonROMNativeCall.allowance

theorem bank_put_logical_charge (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat)
    (limit : Word dataWidth) (frame : WordHashFlatControl.Frame dataWidth) (destination : Bool)
    (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth) (key value : Word dataWidth)
    (logical : StackState dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : Rep base.val capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base.val capacity a→logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base.val capacity limit frame destination)
    (state : Live dataWidth) (hn : CoreRep dataWidth state.val.backend physical)
    (hi : WordHashCommonBackendIngress.InputRep state.val
      (WordHashMaterializedSetup.source limit frame physical.store.heap scratch
        (WordHashControlFrames.live frame destination) key (word dataWidth 0)))
    (payload : state.val.backend.extra .address=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) value) :
    (WordHashCommonBackendBankPut.profile dataWidth base destination state (by have hh:=geo.literals;omega)).2≤
      bankFactor*(WordHashInteriorBankCost.putProfile limit frame destination heap scratch key value logical).2 := by
  let lready:=WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch
    (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value logical
  let pready:=WordHashPhysicalBank.hashed limit frame destination scratch
    (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value physical
  let lentered:=WordHashInteriorKernelCost.replacementRaw value lready
  let pentered:=WordHashPhysicalCaller.write (.argument .live) value pready
  have hw:=WordHashPhysicalBank.layout_window base.val capacity limit frame destination geo
  have hr:=WordHashPhysicalBank.hashed_refines base.val capacity limit frame destination heap scratch
    (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value logical physical h hm
  have hc:=WordHashPhysicalBank.hashed_context limit frame destination heap scratch
    (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value logical geo.literals hw.2.2
  have he : Rep base.val capacity lentered pentered := by
    dsimp only [lentered,pentered]
    rw [WordHashPhysicalBank.replacement_full]
    exact WordHashPhysicalCaller.write_refines base.val capacity (.argument .live) value value lready pready hr rfl
  have hctx : WordHashInteriorStore.context lentered.store=WordHashInteriorStore.context lready.store := by
    dsimp only [lentered]
    rw [WordHashInteriorKernelCost.replacement_store,WordHashInteriorStore.context_write_argument]
  have hh:=WordHashCommonBackendBankLiveFront.hashed_refines dataWidth limit frame destination scratch
    (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value state physical hn hi
  have samePayload : (WordHashCommonBackendBankLiveFront.hashed dataWidth destination .value state).1.val.backend.extra .address=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) value :=
    (WordHashCommonBackendPayloadFrame.live_hashed_address dataWidth destination .value state).trans payload
  have hp:=WordHashCommonBackendPayload.install_refines dataWidth _ _ value hh.1 samePayload
  have hb:=prepared_logical_charge dataWidth base capacity _ _ _ _ lentered pentered he
    (WordHashCommonBackendBankPut.prepare dataWidth destination state) hp.1 _ (Nat.add_le_add hh.2 hp.2)
    geo.fits (hctx.trans hc) hw.1 hw.2.1 (by have hl:=geo.literals;omega)
  exact WordHashCommonBackendQueryTransfer.absorb _ _ _ _ _ _ hb
    (WordHashPhysicalBankCost.put_tail_bound limit frame destination heap scratch key value logical)

end DynamicLexBFS.WordHashCommonBackendBankPutTransfer
