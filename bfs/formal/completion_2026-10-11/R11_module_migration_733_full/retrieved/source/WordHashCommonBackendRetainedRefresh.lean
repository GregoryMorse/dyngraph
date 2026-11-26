module
public import WordHashCommonBackendControlLimit

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRetainedRefresh
open WordHashLookupPacket (Word)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendControlLimit (State)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendControlRefresh.run

theorem save_refines (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.control physical)
    (cache : Cache dataWidth state.control.bank.bank.backend) :
    Rep (WordHashCommonBackendControlLimit.save dataWidth state).1.control physical ∧
    Cache dataWidth (WordHashCommonBackendControlLimit.save dataWidth state).1.control.bank.bank.backend ∧
    (WordHashCommonBackendControlLimit.save dataWidth state).1.limit=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget)
        (WordHashCommonBackendArgumentStage.limit physical.core) ∧
    (WordHashCommonBackendControlLimit.save dataWidth state).2≤6 := by
  have hs:=WordHashCommonBackendControlLimit.save_refines dataWidth state physical.core h.1 cache
  refine ⟨⟨hs.1,?_⟩,hs.2⟩
  intro counter
  rw [(WordHashCommonBackendControlLimit.save_preserves dataWidth state).2.2.1]
  exact h.2 counter

theorem save_ready (dataWidth : Nat) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control) :
    WordHashCommonBackendControlRefresh.Ready dataWidth
      (WordHashCommonBackendControlLimit.save dataWidth state).1.control := by
  obtain ⟨cache,physical,h⟩:=ready
  have hs:=save_refines dataWidth state physical h cache
  exact ⟨hs.2.1,physical,hs.1⟩

theorem save_encoded (dataWidth : Nat) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control) :
    ∃ saved : Word dataWidth,(WordHashCommonBackendControlLimit.save dataWidth state).1.limit=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) saved := by
  obtain ⟨cache,physical,h⟩:=ready
  exact ⟨WordHashCommonBackendArgumentStage.limit physical.core,
    (save_refines dataWidth state physical h cache).2.2.1⟩

def refreshSaved (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control) : State dataWidth×Nat :=
  WordHashCommonBackendControlLimit.replaceControl dataWidth state
    (WordHashCommonBackendControlRefresh.run dataWidth destination state.control ready)

theorem refreshed_limit (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control) :
    (refreshSaved dataWidth destination state ready).1.limit=state.limit :=
  WordHashCommonBackendControlLimit.replace_keeps_limit dataWidth state
    (WordHashCommonBackendControlRefresh.run dataWidth destination state.control ready)

theorem refreshed_refines (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.control physical)
    (cache : Cache dataWidth state.control.bank.bank.backend) :
    Rep (refreshSaved dataWidth destination state ready).1.control
      (WordHashCommonBackendControlRefresh.reference destination physical) ∧
    Cache dataWidth (refreshSaved dataWidth destination state ready).1.control.bank.bank.backend ∧
    (refreshSaved dataWidth destination state ready).2≤206+
      (474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance) :=
  WordHashCommonBackendControlRefresh.run_correct_cost dataWidth destination state.control ready physical h cache

def prepare (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control) : State dataWidth×Nat :=
  let saved:=WordHashCommonBackendControlLimit.save dataWidth state
  let refreshed:=refreshSaved dataWidth destination saved.1 (save_ready dataWidth state ready)
  (refreshed.1,saved.2+refreshed.2)

theorem prepare_correct_cost (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.control physical)
    (cache : Cache dataWidth state.control.bank.bank.backend) :
    Rep (prepare dataWidth destination state ready).1.control
      (WordHashCommonBackendControlRefresh.reference destination physical) ∧
    Cache dataWidth (prepare dataWidth destination state ready).1.control.bank.bank.backend ∧
    (prepare dataWidth destination state ready).1.limit=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget)
        (WordHashCommonBackendArgumentStage.limit physical.core) ∧
    (prepare dataWidth destination state ready).2≤6+(206+
      (474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)) := by
  have hs:=save_refines dataWidth state physical h cache
  have hr:=refreshed_refines dataWidth destination (WordHashCommonBackendControlLimit.save dataWidth state).1
    (save_ready dataWidth state ready) physical hs.1 hs.2.1
  have hl:=refreshed_limit dataWidth destination (WordHashCommonBackendControlLimit.save dataWidth state).1
    (save_ready dataWidth state ready)
  exact ⟨hr.1,hr.2.1,hl.trans hs.2.2.1,Nat.add_le_add hs.2.2.2 hr.2.2⟩

theorem prepare_preserves (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control) :
    (prepare dataWidth destination state ready).1.control.bank.depth=state.control.bank.depth ∧
    (prepare dataWidth destination state ready).1.control.bank.bank.backend.extra .address=
      state.control.bank.bank.backend.extra .address := by
  have hs:=WordHashCommonBackendControlLimit.save_preserves dataWidth state
  have hr:=WordHashCommonBackendControlRefresh.run_preserves dataWidth destination
    (WordHashCommonBackendControlLimit.save dataWidth state).1.control (save_ready dataWidth state ready)
  exact ⟨hr.1.trans hs.1,hr.2.2.trans hs.2.2.2⟩

attribute [local irreducible] prepare

def restored {dataWidth : Nat} (limit : Word dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashPhysicalControl.State dataWidth :=
  {physical with core:=WordHashPhysicalCaller.write (.argument .live) limit physical.core}

theorem restore_refines (dataWidth : Nat) (state : State dataWidth) (limit : Word dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.control physical)
    (cache : Cache dataWidth state.control.bank.bank.backend)
    (held : state.limit=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) limit) :
    Rep (WordHashCommonBackendControlLimit.restore dataWidth state).1.control (restored limit physical) ∧
    Cache dataWidth (WordHashCommonBackendControlLimit.restore dataWidth state).1.control.bank.bank.backend ∧
    (WordHashCommonBackendControlLimit.restore dataWidth state).2≤6 := by
  have hr:=WordHashCommonBackendControlLimit.restore_refines dataWidth state limit physical.core h.1 cache held
  refine ⟨⟨hr.1,?_⟩,hr.2⟩
  intro counter
  rw [(WordHashCommonBackendControlLimit.restore_preserves dataWidth state).2.2.1]
  exact h.2 counter

def finish (dataWidth : Nat) (prepared : State dataWidth×Nat) : State dataWidth×Nat :=
  let result:=WordHashCommonBackendControlLimit.restore dataWidth prepared.1
  (result.1,prepared.2+result.2)

theorem finish_correct_cost (dataWidth : Nat) (prepared : State dataWidth×Nat) (limit : Word dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep prepared.1.control physical)
    (cache : Cache dataWidth prepared.1.control.bank.bank.backend)
    (held : prepared.1.limit=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) limit)
    (charge : Nat) (hc : prepared.2≤charge) :
    Rep (finish dataWidth prepared).1.control (restored limit physical) ∧
    Cache dataWidth (finish dataWidth prepared).1.control.bank.bank.backend ∧
    (finish dataWidth prepared).2≤charge+6 := by
  have hr:=restore_refines dataWidth prepared.1 limit physical h cache held
  exact ⟨hr.1,hr.2.1,Nat.add_le_add hc hr.2.2⟩

def run (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control) : State dataWidth×Nat :=
  finish dataWidth (prepare dataWidth destination state ready)

theorem finish_preserves (dataWidth : Nat) (prepared : State dataWidth×Nat) :
    (finish dataWidth prepared).1.control.bank.depth=prepared.1.control.bank.depth ∧
    (finish dataWidth prepared).1.control.bank.bank.backend.extra .address=
      prepared.1.control.bank.bank.backend.extra .address := by
  have hp:=WordHashCommonBackendControlLimit.restore_preserves dataWidth prepared.1
  exact ⟨hp.1,hp.2.2.2.2⟩

theorem finish_limit (dataWidth : Nat) (prepared : State dataWidth×Nat) :
    (finish dataWidth prepared).1.limit=prepared.1.limit :=
  (WordHashCommonBackendControlLimit.restore_preserves dataWidth prepared.1).2.2.2.1

def held (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control) : State dataWidth×Nat :=
  finish dataWidth (refreshSaved dataWidth destination state ready)

theorem held_correct_cost (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control)
    (limit : Word dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.control physical)
    (cache : Cache dataWidth state.control.bank.bank.backend)
    (hl : state.limit=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) limit) :
    Rep (held dataWidth destination state ready).1.control
      (restored limit (WordHashCommonBackendControlRefresh.reference destination physical)) ∧
    Cache dataWidth (held dataWidth destination state ready).1.control.bank.bank.backend ∧
    (held dataWidth destination state ready).2≤(206+
      (474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance))+6 := by
  have hr:=refreshed_refines dataWidth destination state ready physical h cache
  exact finish_correct_cost dataWidth (refreshSaved dataWidth destination state ready) limit
    (WordHashCommonBackendControlRefresh.reference destination physical) hr.1 hr.2.1
    ((refreshed_limit dataWidth destination state ready).trans hl) _ hr.2.2

theorem held_limit (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control) :
    (held dataWidth destination state ready).1.limit=state.limit :=
  (finish_limit dataWidth (refreshSaved dataWidth destination state ready)).trans
    (refreshed_limit dataWidth destination state ready)

theorem held_preserves (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control) :
    (held dataWidth destination state ready).1.control.bank.depth=state.control.bank.depth ∧
    (held dataWidth destination state ready).1.control.bank.bank.backend.extra .address=
      state.control.bank.bank.backend.extra .address := by
  have hr:=WordHashCommonBackendControlRefresh.run_preserves dataWidth destination state.control ready
  have hf:=finish_preserves dataWidth (refreshSaved dataWidth destination state ready)
  exact ⟨hf.1.trans hr.1,hf.2.trans hr.2.2⟩

def reference {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashPhysicalControl.State dataWidth :=
  restored (WordHashCommonBackendArgumentStage.limit physical.core)
    (WordHashCommonBackendControlRefresh.reference destination physical)

theorem run_correct_cost (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.control physical)
    (cache : Cache dataWidth state.control.bank.bank.backend) :
    Rep (run dataWidth destination state ready).1.control (reference destination physical) ∧
    Cache dataWidth (run dataWidth destination state ready).1.control.bank.bank.backend ∧
    (run dataWidth destination state ready).2≤(6+(206+
      (474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)))+6 := by
  have hp:=prepare_correct_cost dataWidth destination state ready physical h cache
  exact finish_correct_cost dataWidth (prepare dataWidth destination state ready)
    (WordHashCommonBackendArgumentStage.limit physical.core)
    (WordHashCommonBackendControlRefresh.reference destination physical) hp.1 hp.2.1 hp.2.2.1 _ hp.2.2.2

theorem reference_limit {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendArgumentStage.limit (reference destination physical).core=
      WordHashCommonBackendArgumentStage.limit physical.core :=
  WordHashCommonBackendControlLimit.restored_limit _ _

theorem run_preserves (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control) :
    (run dataWidth destination state ready).1.control.bank.depth=state.control.bank.depth ∧
    (run dataWidth destination state ready).1.control.bank.bank.backend.extra .address=
      state.control.bank.bank.backend.extra .address := by
  have hp:=prepare_preserves dataWidth destination state ready
  have hf:=finish_preserves dataWidth (prepare dataWidth destination state ready)
  exact ⟨hf.1.trans hp.1,hf.2.trans hp.2⟩

theorem run_ready (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendControlRefresh.Ready dataWidth state.control) :
    WordHashCommonBackendControlRefresh.Ready dataWidth (run dataWidth destination state ready).1.control := by
  obtain ⟨cache,physical,h⟩:=ready
  have hp:=run_correct_cost dataWidth destination state ⟨cache,physical,h⟩ physical h cache
  exact ⟨hp.2.1,reference destination physical,hp.1⟩

end DynamicLexBFS.WordHashCommonBackendRetainedRefresh
