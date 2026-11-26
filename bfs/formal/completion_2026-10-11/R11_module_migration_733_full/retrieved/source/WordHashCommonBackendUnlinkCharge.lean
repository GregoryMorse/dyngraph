module
public import WordHashCommonBackendUnlink
public import WordHashPhysicalUnlinkCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkCharge
open WordHashLookupPacket (Word)
open WordHashCommonBackendUnlinkControl (Live)

theorem reference_charge (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat) (initialized live : Word dataWidth)
    (logical : WordHashInteriorUnlinkCost.StackState dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (state : Live dataWidth) (depth : Word dataWidth)
    (native : WordHashCommonBackendDepth.Rep dataWidth state.val physical depth)
    (h : WordHashPhysicalStack.Rep base.val capacity logical physical)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth)
    (hs : logical.words.length+4*(WordHashInteriorLookup.fuel logical.store).val≤capacity) :
    (WordHashCommonBackendUnlink.profile dataWidth base state).2≤
      WordHashCommonBackendUnlink.factor*(WordHashInteriorUnlinkCost.profile logical).2+2 := by
  have hn:=WordHashCommonBackendUnlink.profile_bound dataWidth base state physical depth native
  have hv:=WordHashPhysicalUnlinkCost.physical_visits_equal base.val capacity start cap initialized live logical physical h hw hc hb hf hword hs
  rw [hv] at hn
  have hm:=Nat.mul_le_mul_left WordHashCommonBackendUnlink.factor (WordHashPhysicalUnlinkCost.logical_visits_work logical)
  exact Nat.le_trans hn (Nat.add_le_add_right hm 2)

theorem run_correct_reference_charge (dataWidth : Nat) (base : Word dataWidth) (capacity start cap : Nat) (initialized live : Word dataWidth)
    (logical : WordHashInteriorUnlinkCost.StackState dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (state : Live dataWidth) (depth : Word dataWidth)
    (native : WordHashCommonBackendDepth.Rep dataWidth state.val physical depth)
    (h : WordHashPhysicalStack.Rep base.val capacity logical physical)
    (hw : base.val+capacity<2^dataWidth)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment dataWidth start cap initialized live)
    (hb : start+7*cap≤base.val) (hf : start+7*cap<2^dataWidth) (hword : 7<2^dataWidth)
    (hs : logical.words.length+4*(WordHashInteriorLookup.fuel logical.store).val≤capacity) :
    WordHashCommonBackendDepth.Rep dataWidth (WordHashCommonBackendUnlink.run dataWidth base state).val
      (WordHashPhysicalLoops.unlink base.val physical) (WordHashLookupPacket.word dataWidth 0) ∧
    WordHashPhysicalStack.Rep base.val capacity (WordHashInteriorUnlinkCost.unlinkRaw logical)
      (WordHashPhysicalLoops.unlink base.val physical) ∧
    (WordHashCommonBackendUnlink.profile dataWidth base state).2≤
      WordHashCommonBackendUnlink.factor*(WordHashInteriorUnlinkCost.profile logical).2+2 :=
  ⟨WordHashCommonBackendUnlink.run_refines dataWidth base state physical depth native,
    WordHashPhysicalLoops.unlink_refines base.val capacity start cap initialized live logical physical h hw hc hb hf hword hs,
    reference_charge dataWidth base capacity start cap initialized live logical physical state depth native h hw hc hb hf hword hs⟩

end DynamicLexBFS.WordHashCommonBackendUnlinkCharge
