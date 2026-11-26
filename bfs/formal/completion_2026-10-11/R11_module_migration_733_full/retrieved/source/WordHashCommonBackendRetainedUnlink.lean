module
public import WordHashCommonBackendRetainedPut
public import WordHashCommonBackendUnlinkCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRetainedUnlink
open WordHashLookupPacket (Word word)
open WordHashCommonBackendControlLimit (State)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendArgumentStage (limit frame scratch key)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendRetainedRefresh.held

def replaceBank (dataWidth : Nat) (state : State dataWidth)
    (bank : WordHashCommonBackendBankDepth.Live dataWidth) : State dataWidth :=
  ⟨⟨bank.val,state.control.counters⟩,state.limit⟩

theorem replace_bank_rep (dataWidth : Nat) (state : State dataWidth)
    (bank : WordHashCommonBackendBankDepth.Live dataWidth)
    (before : WordHashPhysicalControl.State dataWidth) (after : WordHashPhysicalStack.State dataWidth)
    (h : Rep state.control before) (hc : WordHashCommonBackendCore.CoreRep dataWidth bank.val.bank.backend after) :
    Rep (replaceBank dataWidth state bank).control {before with core:=after} :=
  ⟨hc,h.2⟩

def callReference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  let core:=WordHashPhysicalBank.unlink base.val (limit physical.core) (frame physical.core)
    destination (scratch physical.core) (key physical.core) physical.core
  WordHashCommonBackendCounterResult.reference destination {physical with core:=core}

def callCharge {dataWidth : Nat} (base : Word dataWidth) (destination : Bool)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  (204+WordHashCommonBackendUnlinkCall.bodyCharge base (limit physical.core) (frame physical.core)
    destination (scratch physical.core) (key physical.core) physical.core)+12

def finishCall (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (removed : WordHashCommonBackendBankDepth.Live dataWidth×Nat) : State dataWidth×Nat :=
  let adapted:=replaceBank dataWidth state removed.1
  let recorded:=WordHashCommonBackendCounterResult.profile dataWidth destination adapted.control
  let result:=WordHashCommonBackendControlLimit.replaceControl dataWidth adapted recorded
  (result.1,removed.2+result.2)

theorem finish_correct_cost (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (removed : WordHashCommonBackendBankDepth.Live dataWidth×Nat)
    (physical : WordHashPhysicalControl.State dataWidth) (after : WordHashPhysicalStack.State dataWidth)
    (h : Rep state.control physical) (hc : WordHashCommonBackendCore.CoreRep dataWidth removed.1.val.bank.backend after)
    (hz : removed.1.val.depth=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0))
    (charge : Nat) (hn : removed.2≤charge) :
    Rep (finishCall dataWidth destination state removed).1.control
      (WordHashCommonBackendCounterResult.reference destination {physical with core:=after}) ∧
    Cache dataWidth (finishCall dataWidth destination state removed).1.control.bank.bank.backend ∧
    (finishCall dataWidth destination state removed).1.control.bank.depth=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (finishCall dataWidth destination state removed).2≤charge+12 := by
  have ha:=replace_bank_rep dataWidth state removed.1 physical after h hc
  have hr:=WordHashCommonBackendCounterResult.profile_refines dataWidth destination
    (replaceBank dataWidth state removed.1).control _ ha removed.1.property.1
  have hd:=WordHashCommonBackendCounterResult.profile_preserves dataWidth destination
    (replaceBank dataWidth state removed.1).control
  exact ⟨hr.1,hr.2.1,hd.1.trans hz,Nat.add_le_add hn hr.2.2⟩

theorem finish_limit (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (removed : WordHashCommonBackendBankDepth.Live dataWidth×Nat) :
    (finishCall dataWidth destination state removed).1.limit=state.limit :=
  WordHashCommonBackendControlLimit.replace_keeps_limit dataWidth (replaceBank dataWidth state removed.1)
    (WordHashCommonBackendCounterResult.profile dataWidth destination (replaceBank dataWidth state removed.1).control)

def call (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.control.bank.bank.backend)
    (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  finishCall dataWidth destination state
    (WordHashCommonBackendUnlinkCall.profile dataWidth base destination state.control.bank ready hword)

theorem call_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.control.bank.bank.backend) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.control physical)
    (cache : Cache dataWidth state.control.bank.bank.backend) :
    Rep (call dataWidth base destination state ready hword).1.control (callReference base destination physical) ∧
    Cache dataWidth (call dataWidth base destination state ready hword).1.control.bank.bank.backend ∧
    (call dataWidth base destination state ready hword).1.control.bank.depth=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (call dataWidth base destination state ready hword).2≤callCharge base destination physical := by
  let removed:=WordHashCommonBackendUnlinkCall.profile dataWidth base destination state.control.bank ready hword
  have hp:=WordHashCommonBackendUnlinkCall.run_correct_cost dataWidth base destination state.control.bank
    ready hword physical.core h.1 cache
  rw [WordHashCommonBackendUnlinkCall.run_erasure] at hp
  exact finish_correct_cost dataWidth destination state removed physical
    (WordHashPhysicalBank.unlink base.val (limit physical.core) (frame physical.core)
      destination (scratch physical.core) (key physical.core) physical.core) h hp.1 hp.2.1 _ hp.2.2

theorem call_limit (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.control.bank.bank.backend) (hword : 7<2^dataWidth) :
    (call dataWidth base destination state ready hword).1.limit=state.limit :=
  finish_limit dataWidth destination state
    (WordHashCommonBackendUnlinkCall.profile dataWidth base destination state.control.bank ready hword)

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control)
    (encoded : ∃ saved : Word dataWidth,state.limit=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) saved)
    (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  let refreshed:=WordHashCommonBackendRetainedRefresh.held dataWidth destination state ready
  let removed:=call dataWidth base destination refreshed.1
    (WordHashCommonBackendRetainedPut.held_ready dataWidth destination state ready encoded) hword
  (removed.1,refreshed.2+removed.2)

def reference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (saved : Word dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  callReference base destination (WordHashCommonBackendRetainedRefresh.restored saved
    (WordHashCommonBackendControlRefresh.reference destination physical))

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control)
    (encoded : ∃ saved : Word dataWidth,state.limit=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) saved) (saved : Word dataWidth)
    (hl : state.limit=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) saved)
    (hword : 7<2^dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.control physical)
    (cache : Cache dataWidth state.control.bank.bank.backend) :
    Rep (run dataWidth base destination state ready encoded hword).1.control
      (reference base destination saved physical) ∧
    Cache dataWidth (run dataWidth base destination state ready encoded hword).1.control.bank.bank.backend ∧
    (run dataWidth base destination state ready encoded hword).1.control.bank.depth=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (run dataWidth base destination state ready encoded hword).2≤
      ((206+(474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance))+6)+
      callCharge base destination (WordHashCommonBackendRetainedRefresh.restored saved
        (WordHashCommonBackendControlRefresh.reference destination physical)) := by
  have hr:=WordHashCommonBackendRetainedRefresh.held_correct_cost dataWidth destination state ready saved physical h cache hl
  have hp:=call_correct_cost dataWidth base destination
    (WordHashCommonBackendRetainedRefresh.held dataWidth destination state ready).1
    (WordHashCommonBackendRetainedPut.held_ready dataWidth destination state ready encoded) hword _ hr.1 hr.2.1
  exact ⟨hp.1,hp.2.1,hp.2.2.1,Nat.add_le_add hr.2.2 hp.2.2.2⟩

theorem run_limit (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control)
    (encoded : ∃ saved : Word dataWidth,state.limit=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) saved) (hword : 7<2^dataWidth) :
    (run dataWidth base destination state ready encoded hword).1.limit=state.limit := by
  exact (call_limit dataWidth base destination
    (WordHashCommonBackendRetainedRefresh.held dataWidth destination state ready).1
    (WordHashCommonBackendRetainedPut.held_ready dataWidth destination state ready encoded) hword).trans
    (WordHashCommonBackendRetainedRefresh.held_limit dataWidth destination state ready)

def start (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control)
    (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  let saved:=WordHashCommonBackendControlLimit.save dataWidth state
  let removed:=run dataWidth base destination saved.1
    (WordHashCommonBackendRetainedRefresh.save_ready dataWidth state ready)
    (WordHashCommonBackendRetainedRefresh.save_encoded dataWidth state ready) hword
  (removed.1,saved.2+removed.2)

theorem start_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.control physical)
    (cache : Cache dataWidth state.control.bank.bank.backend) :
    Rep (start dataWidth base destination state ready hword).1.control
      (reference base destination (limit physical.core) physical) ∧
    Cache dataWidth (start dataWidth base destination state ready hword).1.control.bank.bank.backend ∧
    (start dataWidth base destination state ready hword).1.limit=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (limit physical.core) ∧
    (start dataWidth base destination state ready hword).1.control.bank.depth=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (start dataWidth base destination state ready hword).2≤6+
      (((206+(474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance))+6)+
        callCharge base destination (WordHashCommonBackendRetainedRefresh.restored (limit physical.core)
          (WordHashCommonBackendControlRefresh.reference destination physical))) := by
  have hs:=WordHashCommonBackendRetainedRefresh.save_refines dataWidth state physical h cache
  have hp:=run_correct_cost dataWidth base destination (WordHashCommonBackendControlLimit.save dataWidth state).1
    (WordHashCommonBackendRetainedRefresh.save_ready dataWidth state ready)
    (WordHashCommonBackendRetainedRefresh.save_encoded dataWidth state ready)
    (limit physical.core) hs.2.2.1 hword physical hs.1 hs.2.1
  have hl:=run_limit dataWidth base destination (WordHashCommonBackendControlLimit.save dataWidth state).1
    (WordHashCommonBackendRetainedRefresh.save_ready dataWidth state ready)
    (WordHashCommonBackendRetainedRefresh.save_encoded dataWidth state ready) hword
  exact ⟨hp.1,hp.2.1,hl.trans hs.2.2.1,hp.2.2.1,Nat.add_le_add hs.2.2.2 hp.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendRetainedUnlink
