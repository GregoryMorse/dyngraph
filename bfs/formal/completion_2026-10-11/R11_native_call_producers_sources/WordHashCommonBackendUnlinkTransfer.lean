import WordHashCommonBackendBankUnlink
import WordHashCommonBackendQueryTransfer
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkTransfer
open WordHashLookupPacket (Word word Packet)
open WordHashPhysicalStack (Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendBankDepth (Live)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendUnlink.factor
  WordHashCommonBackendBankUnlinkLoop.profile WordHashInteriorKernelCost.chainProfile

theorem charge_arithmetic (allowance factor visits actual reference : Nat)
    (h : actual≤2+((allowance+240)+(factor*visits+2)+(allowance+392)))
    (hv : visits+1≤reference) : actual≤((2*allowance+636)+factor)*reference := by
  have h1 : 1≤reference := by omega
  have hn : visits≤reference := by omega
  have hf:=Nat.mul_le_mul_left factor hn
  have ha:=Nat.mul_le_mul_left (2*allowance+636) h1
  rw [Nat.mul_one] at ha
  rw [Nat.add_mul]
  omega

theorem prefix_stack_refines (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : Rep base.val capacity logical physical)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth)
    (hs : logical.words.length+4+4*(word dataWidth (live.val+1)).val≤capacity) :
    Rep base.val capacity (WordHashPhysicalUnlinkCost.ready logical)
      (WordHashCommonBackendUnlinkEdges.prefixExpected base physical) := by
  let pushed:=WordHashInteriorUnlinkCost.run WordHashInteriorKernelCost.rootPushCode logical
  have hp:=WordHashPhysicalStack.run_refines base.val capacity WordHashInteriorKernelCost.rootPushCode logical physical h
    WordHashCommonBackendUnlinkEdges.root_supported hw (by change logical.words.length+4≤capacity;omega)
  have hctx : WordHashInteriorStore.context pushed.store=WordHashWordFields.environment dataWidth start cap initialized live := hc
  exact WordHashPhysicalKernels.prepare_unlink_refines base.val capacity start cap initialized live pushed _ hp hw hctx hb hf hword

theorem prefix_visits_bound (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : Rep base.val capacity logical physical)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth)
    (hs : logical.words.length+4+4*(word dataWidth (live.val+1)).val≤capacity) :
    WordHashUnlinkMachine.visits base.val (WordHashCommonBackendUnlinkEdges.prefixExpected base physical)+1≤
      (WordHashInteriorKernelCost.chainProfile logical).2 := by
  let pushed:=WordHashInteriorUnlinkCost.run WordHashInteriorKernelCost.rootPushCode logical
  have hp:=prefix_stack_refines dataWidth base capacity start cap initialized live logical physical h hw hc hb hf hword hs
  have hctxp : WordHashInteriorStore.context pushed.store=WordHashWordFields.environment dataWidth start cap initialized live := hc
  have hctx : WordHashInteriorStore.context (WordHashPhysicalUnlinkCost.ready logical).store=
      WordHashWordFields.environment dataWidth start cap initialized live :=
    (WordHashInteriorKernels.unlink_prepared_context pushed.store).trans hctxp
  have hspace : (WordHashPhysicalUnlinkCost.ready logical).words.length+
      4*(WordHashInteriorLookup.fuel (WordHashPhysicalUnlinkCost.ready logical).store).val≤capacity := by
    unfold WordHashPhysicalUnlinkCost.ready
    rw [WordHashInteriorKernelCost.prepared_words,WordHashPhysicalKernels.prepared_fuel start cap initialized live pushed hctxp hword]
    change logical.words.length+4+4*(word dataWidth (live.val+1)).val≤capacity
    exact hs
  have hv:=WordHashPhysicalUnlinkCost.physical_visits_equal base.val capacity start cap initialized live
    (WordHashPhysicalUnlinkCost.ready logical) (WordHashCommonBackendUnlinkEdges.prefixExpected base physical)
    hp hw hctx hb hf hword hspace
  rw [hv]
  exact Nat.le_trans (Nat.add_le_add_right (WordHashPhysicalUnlinkCost.logical_visits_work _) 1)
    (WordHashPhysicalUnlinkCost.chain_tail_bound logical)

def loopFactor : Nat := (2*WordHashCommonROMNativeCall.allowance+636)+WordHashCommonBackendUnlink.factor

set_option diagnostics true in
theorem loop_logical_charge (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : Rep base.val capacity logical physical)
    (state : Live dataWidth) (hn : CoreRep dataWidth state.val.bank.backend physical)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth)
    (hs : logical.words.length+4+4*(word dataWidth (live.val+1)).val≤capacity) :
    (WordHashCommonBackendBankUnlinkLoop.profile dataWidth base state hword).2≤
      loopFactor*(WordHashInteriorKernelCost.chainProfile logical).2 := by
  have hcharge : (WordHashCommonBackendBankUnlinkLoop.profile dataWidth base state hword).2≤2+
      ((WordHashCommonROMNativeCall.allowance+240)+
        (WordHashCommonBackendUnlink.factor*WordHashUnlinkMachine.visits base.val
          (WordHashCommonBackendUnlinkEdges.prefixExpected base physical)+2)+
        (WordHashCommonROMNativeCall.allowance+392)) :=
    (WordHashCommonBackendBankUnlinkLoop.run_correct_cost dataWidth base state hword physical hn).2.2
  have hv:=prefix_visits_bound dataWidth base capacity start cap initialized live logical physical h hw hc hb hf hword hs
  exact charge_arithmetic WordHashCommonROMNativeCall.allowance WordHashCommonBackendUnlink.factor
    (WordHashUnlinkMachine.visits base.val (WordHashCommonBackendUnlinkEdges.prefixExpected base physical))
    (WordHashCommonBackendBankUnlinkLoop.profile dataWidth base state hword).2
    (WordHashInteriorKernelCost.chainProfile logical).2 hcharge hv

theorem prepared_logical_charge (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : Rep base.val capacity logical physical)
    (prepared : Live dataWidth × Nat) (hn : CoreRep dataWidth prepared.1.val.bank.backend physical)
    (chargeBound : Nat) (hp : prepared.2≤chargeBound)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth)
    (hs : logical.words.length+4+4*(word dataWidth (live.val+1)).val≤capacity) :
    (WordHashCommonBackendBankUnlink.profilePrepared dataWidth base prepared hword).2≤chargeBound+
      loopFactor*(WordHashInteriorKernelCost.chainProfile logical).2+WordHashCommonROMNativeCall.allowance := by
  have hq:=loop_logical_charge dataWidth base capacity start cap initialized live logical physical h prepared.1 hn hw hc hb hf hword hs
  have hc':=WordHashCommonBackendBankUnlinkLoop.run_correct_cost dataWidth base prepared.1 hword physical hn
  rw [WordHashCommonBackendBankUnlinkLoop.run_erasure] at hc'
  have hr:=WordHashCommonBackendBankUnlink.returned_refines dataWidth _ _ hc'.1
  exact Nat.add_le_add (Nat.add_le_add hp hq) hr.2

def bankFactor : Nat := ((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57)+
  loopFactor+WordHashCommonROMNativeCall.allowance

theorem bank_unlink_logical_charge (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat)
    (limit : Word dataWidth) (frame : WordHashFlatControl.Frame dataWidth) (destination : Bool)
    (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth) (key : Word dataWidth)
    (logical : StackState dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : Rep base.val capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base.val capacity a→logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base.val capacity limit frame destination)
    (hs : logical.words.length+4+4*(word dataWidth ((WordHashControlFrames.live frame destination).val+1)).val≤capacity)
    (state : Live dataWidth) (hn : CoreRep dataWidth state.val.bank.backend physical)
    (hi : WordHashCommonBackendIngress.InputRep state.val.bank
      (WordHashMaterializedSetup.source limit frame physical.store.heap scratch
        (WordHashControlFrames.live frame destination) key (word dataWidth 0))) :
    (WordHashCommonBackendBankUnlink.profile dataWidth base destination state (by have hh:=geo.literals;omega)).2≤
      bankFactor*(WordHashInteriorBankCost.unlinkProfile limit frame destination heap scratch key logical).2 := by
  let lready:=WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch
    (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value logical
  let pready:=WordHashPhysicalBank.hashed limit frame destination scratch
    (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value physical
  have hw:=WordHashPhysicalBank.layout_window base.val capacity limit frame destination geo
  have hr:=WordHashPhysicalBank.hashed_refines base.val capacity limit frame destination heap scratch
    (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value logical physical h hm
  have hc:=WordHashPhysicalBank.hashed_context limit frame destination heap scratch
    (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value logical geo.literals hw.2.2
  have hspace : lready.words.length+4+4*(word dataWidth ((WordHashControlFrames.live frame destination).val+1)).val≤capacity := by
    dsimp only [lready]
    rw [WordHashInteriorBankCost.hashed_words]
    exact hs
  have hp:=WordHashCommonBackendBankUnlink.start_refines dataWidth limit frame destination scratch key state physical hn hi
  have hb:=prepared_logical_charge dataWidth base capacity _ _ _ _ lready pready hr
    (WordHashCommonBackendBankUnlink.start dataWidth destination state) hp.1 _ hp.2
    geo.fits hc hw.1 hw.2.1 (by have hl:=geo.literals;omega) hspace
  exact WordHashCommonBackendQueryTransfer.absorb _ _ _ _ _ _ hb
    (WordHashPhysicalBankCost.unlink_tail_bound limit frame destination heap scratch key logical)

end DynamicLexBFS.WordHashCommonBackendUnlinkTransfer
