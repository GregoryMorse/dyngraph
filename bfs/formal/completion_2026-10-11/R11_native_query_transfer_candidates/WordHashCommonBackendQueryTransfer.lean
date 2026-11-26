import WordHashCommonBackendBankQuery
import WordHashPhysicalBankCost
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendQueryTransfer
open WordHashLookupPacket (Word)
open WordHashCommonBackendCore (CoreRep)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendLookup.factor

theorem prepared_visit_charge (dataWidth : Nat) (base : Word dataWidth)
    (prepared : WordHashCommonBackendLookupControl.Live dataWidth × Nat)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth prepared.1.val physical)
    (chargeBound : Nat) (hc : prepared.2≤chargeBound) :
    (WordHashCommonBackendQuery.profilePrepared dataWidth base prepared).2≤chargeBound+
      WordHashCommonBackendLookup.factor*WordHashCommonBackendLookup.visits base physical := by
  have hp:=WordHashCommonBackendLookup.profile_refines dataWidth base prepared.1 physical h
  exact Nat.add_le_add hc hp.2

theorem query_visit_charge (dataWidth : Nat) (base : Word dataWidth)
    (state : WordHashCommonBackendLookupControl.Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val physical) :
    (WordHashCommonBackendQuery.profile dataWidth base state hword).2≤
      WordHashCommonROMNativeCall.allowance+30+WordHashCommonBackendLookup.factor*
        WordHashCommonBackendLookup.visits base (WordHashPhysicalKernels.prepareQuery base.val physical) := by
  have hp:=WordHashCommonBackendPreparation.prepare_refines dataWidth base true state hword physical h
  have hc:=hp.2
  simp only [ite_true] at hc
  exact prepared_visit_charge dataWidth base
    (WordHashCommonBackendPreparation.prepare dataWidth base true state hword)
    (WordHashPhysicalKernels.prepareQuery base.val physical) hp.1
    (WordHashCommonROMNativeCall.allowance+30) hc

theorem bank_lookup_visit_charge (dataWidth : Nat) (base : Word dataWidth)
    (state : WordHashCommonBackendBankState.Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    (WordHashCommonBackendBankState.lookup dataWidth base state hword).2≤
      WordHashCommonROMNativeCall.allowance+30+WordHashCommonBackendLookup.factor*
        WordHashCommonBackendLookup.visits base (WordHashPhysicalKernels.prepareQuery base.val physical) :=
  query_visit_charge dataWidth base (WordHashCommonBackendBankState.backendLive state) hword physical h

theorem prepared_visits_logical (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : WordHashInteriorUnlinkCost.StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : WordHashPhysicalStack.Rep base.val capacity logical physical)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth) :
    WordHashCommonBackendLookup.visits base (WordHashPhysicalKernels.prepareQuery base.val physical)+1≤
      (WordHashInteriorKernelCost.queryProfile logical).2 := by
  let ready : WordHashInteriorUnlinkCost.StackState dataWidth:=
    {logical with store:=WordHashInteriorLookup.prepared logical.store}
  have hr:=WordHashPhysicalKernels.prepare_query_refines base.val capacity start cap initialized live logical physical h hw hc hb hf hword
  have hctx:=(WordHashInteriorLookup.prepared_context logical.store).trans hc
  have hv:=WordHashPhysicalMutationCost.lookup_visits_equal base.val capacity start cap initialized live ready
    (WordHashPhysicalKernels.prepareQuery base.val physical) hr hw hctx hb hf hword
  rw [WordHashCommonBackendLookupCharge.visits_eq,hv]
  have hl:=WordHashPhysicalMutationCost.logical_lookup_work ready.store
  have ht:=WordHashPhysicalLoopCost.query_tail_bound logical.store
  rw [WordHashInteriorKernelCost.query_charge]
  exact Nat.le_trans (Nat.add_le_add_right hl 1) ht

theorem bank_lookup_logical_charge (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : WordHashInteriorUnlinkCost.StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : WordHashPhysicalStack.Rep base.val capacity logical physical)
    (state : WordHashCommonBackendBankState.Live dataWidth) (hn : CoreRep dataWidth state.val.backend physical)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth) :
    (WordHashCommonBackendBankState.lookup dataWidth base state hword).2≤
      (WordHashCommonROMNativeCall.allowance+30+WordHashCommonBackendLookup.factor)*
        (WordHashInteriorKernelCost.queryProfile logical).2 := by
  have hp:=bank_lookup_visit_charge dataWidth base state hword physical hn
  have hv:=prepared_visits_logical dataWidth base capacity start cap initialized live logical physical h hw hc hb hf hword
  have hq : 1≤(WordHashInteriorKernelCost.queryProfile logical).2 := by omega
  have hle : WordHashCommonBackendLookup.visits base (WordHashPhysicalKernels.prepareQuery base.val physical)≤
      (WordHashInteriorKernelCost.queryProfile logical).2 := by omega
  have hm:=Nat.mul_le_mul_left WordHashCommonBackendLookup.factor hle
  have ha:=Nat.mul_le_mul_left (WordHashCommonROMNativeCall.allowance+30) hq
  rw [Nat.mul_one] at ha
  rw [Nat.add_mul]
  omega

theorem prepared_logical_charge (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat)
    (initialized live : Word dataWidth) (logical : WordHashInteriorUnlinkCost.StackState dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : WordHashPhysicalStack.Rep base.val capacity logical physical)
    (prepared : WordHashCommonBackendBankState.Live dataWidth × Nat)
    (hn : CoreRep dataWidth prepared.1.val.backend physical) (chargeBound : Nat) (hp : prepared.2≤chargeBound)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth) :
    (WordHashCommonBackendBankQuery.profilePrepared dataWidth base prepared hword).2≤chargeBound+
      (WordHashCommonROMNativeCall.allowance+30+WordHashCommonBackendLookup.factor)*
        (WordHashInteriorKernelCost.queryProfile logical).2+WordHashCommonROMNativeCall.allowance := by
  have hq:=bank_lookup_logical_charge dataWidth base capacity start cap initialized live logical physical h prepared.1 hn hw hc hb hf hword
  have hs:=WordHashCommonBackendBankState.lookup_refines dataWidth base prepared.1 hword physical hn
  have hr:=WordHashCommonBackendBankState.caller_refines dataWidth .bankReturn _ _ hs.1
  exact Nat.add_le_add (Nat.add_le_add hp hq) hr.2

theorem absorb (front body back actual part reference : Nat)
    (ha : actual≤front+body*part+back) (hp : part+1≤reference) :
    actual≤(front+body+back)*reference := by
  have h1 : 1≤reference := by omega
  have hpart : part≤reference := by omega
  have hf:=Nat.mul_le_mul_left front h1
  have hb:=Nat.mul_le_mul_left body hpart
  have hr:=Nat.mul_le_mul_left back h1
  simp only [Nat.mul_one] at hf hr
  simp only [Nat.add_mul]
  omega

def bankFactor : Nat := ((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57)+
  (WordHashCommonROMNativeCall.allowance+30+WordHashCommonBackendLookup.factor)+WordHashCommonROMNativeCall.allowance

theorem bank_query_logical_charge (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat)
    (limit : Word dataWidth) (frame : WordHashFlatControl.Frame dataWidth) (destination : Bool)
    (heap : Word dataWidth→Word dataWidth) (scratch : WordHashLookupPacket.Packet dataWidth) (key : Word dataWidth)
    (logical : WordHashInteriorUnlinkCost.StackState dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : WordHashPhysicalStack.Rep base.val capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base.val capacity a→logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base.val capacity limit frame destination)
    (state : WordHashCommonBackendBankState.Live dataWidth) (hn : CoreRep dataWidth state.val.backend physical)
    (hi : WordHashCommonBackendIngress.InputRep state.val
      (WordHashMaterializedSetup.source limit frame physical.store.heap scratch
        (WordHashControlFrames.live frame destination) key (WordHashLookupPacket.word dataWidth 0))) :
    (WordHashCommonBackendBankQuery.profile dataWidth base destination state (by have hh:=geo.literals;omega)).2≤
      bankFactor*(WordHashInteriorBankCost.queryProfile limit frame destination heap scratch key logical).2 := by
  let lready:=WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch
    (WordHashControlFrames.live frame destination) key (WordHashLookupPacket.word dataWidth 0) .value logical
  let pready:=WordHashPhysicalBank.hashed limit frame destination scratch
    (WordHashControlFrames.live frame destination) key (WordHashLookupPacket.word dataWidth 0) .value physical
  have hw:=WordHashPhysicalBank.layout_window base.val capacity limit frame destination geo
  have hr:=WordHashPhysicalBank.hashed_refines base.val capacity limit frame destination heap scratch
    (WordHashControlFrames.live frame destination) key (WordHashLookupPacket.word dataWidth 0) .value logical physical h hm
  have hc:=WordHashPhysicalBank.hashed_context limit frame destination heap scratch
    (WordHashControlFrames.live frame destination) key (WordHashLookupPacket.word dataWidth 0) .value logical geo.literals hw.2.2
  have hp:=WordHashCommonBackendBankLiveFront.hashed_refines dataWidth limit frame destination scratch
    (WordHashControlFrames.live frame destination) key (WordHashLookupPacket.word dataWidth 0) .value state physical hn hi
  have hb:=prepared_logical_charge dataWidth base capacity _ _ _ _ lready pready hr
    (WordHashCommonBackendBankLiveFront.hashed dataWidth destination .value state) hp.1 _ hp.2
    geo.fits hc hw.1 hw.2.1 (by have hh:=geo.literals;omega)
  exact absorb _ _ _ _ _ _ hb (WordHashPhysicalBankCost.query_tail_bound limit frame destination heap scratch key logical)

end DynamicLexBFS.WordHashCommonBackendQueryTransfer
