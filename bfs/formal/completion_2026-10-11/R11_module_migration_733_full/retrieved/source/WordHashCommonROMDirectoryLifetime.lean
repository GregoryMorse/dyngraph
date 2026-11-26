module
public import WordHashCommonROMDirectoryInitialize

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMDirectoryLifetime
open WordHashCommonROMLayout (layout budget)
open WordHashCommonLayout (width)
open WordHashCommonMetadataMachine (State)
open WordHashCommonROMDirectoryIndex (Loaded)
open WordHashCommonROMDirectoryLayout (address)

theorem loaded_transport (dataWidth : Nat) (before after : WordHashCommonRAM.Memory (layout dataWidth budget))
    (same : ∀ slot,slot<WordHashCommonROMDirectoryIndex.values.length →
      after (WordHashCommonROMLayout.address dataWidth budget (WordHashCommonROMDirectoryLayout.start+slot))=
      before (WordHashCommonROMLayout.address dataWidth budget (WordHashCommonROMDirectoryLayout.start+slot)))
    (h : Loaded dataWidth before) : Loaded dataWidth after := by
  intro slot hs
  rw [same slot hs]
  exact h slot hs

theorem header_preserves (dataWidth : Nat) (state : State (layout dataWidth budget))
    (value : WordHashLookupPacket.Word (width (layout dataWidth budget))) (loaded : Loaded dataWidth state.core.memory) :
    Loaded dataWidth (WordHashCommonROMCounter.written dataWidth budget state value).core.memory := by
  have frame : ∀ slot,slot<WordHashCommonROMDirectoryIndex.values.length →
      (WordHashCommonROMCounter.written dataWidth budget state value).core.memory
        (WordHashCommonROMLayout.address dataWidth budget (WordHashCommonROMDirectoryLayout.start+slot))=
      state.core.memory (WordHashCommonROMLayout.address dataWidth budget (WordHashCommonROMDirectoryLayout.start+slot)) := by
    intro slot hs
    exact (WordHashCommonROMRelation.written_match dataWidth state value).memory
      (WordHashCommonROMLayout.address dataWidth budget (WordHashCommonROMDirectoryLayout.start+slot))
      (WordHashCommonROMDirectoryIndex.slot_ne_header dataWidth slot hs)
  exact loaded_transport dataWidth state.core.memory
    (WordHashCommonROMCounter.written dataWidth budget state value).core.memory frame loaded

def selected (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) :=
  WordHashCommonMetadataMachine.execute
    (WordHashCommonROMDirectoryReader.entry (layout dataWidth budget) (WordHashCommonROMDirectoryIndex.index key)) state

theorem selected_count (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) :
    (selected dataWidth key state).2.length=15 := WordHashCommonROMDirectoryReader.entry_length _ _ _

theorem selected_match (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (loaded : Loaded dataWidth state.core.memory) :
    WordHashCommonROMRelation.Match dataWidth (selected dataWidth key state).1 state :=
  WordHashCommonROMRelation.trans
    (WordHashCommonROMRelation.of_view (WordHashCommonROMDirectoryReader.entry_correct dataWidth key state base loaded).1)
    (WordHashCommonROMRelation.written_match dataWidth state _)

theorem selected_control (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (loaded : Loaded dataWidth state.core.memory) :
    (selected dataWidth key state).1.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=
      WordHashLookupPacket.word (width (layout dataWidth budget)) (WordHashCommonROMCatalogueRun.position key) ∧
    ((selected dataWidth key state).1.core.registers .fuel).val=(WordHashCommonPlanCatalogue.code key).length := by
  have h:=WordHashCommonROMDirectoryReader.entry_correct dataWidth key state base loaded
  have hm:=WordHashCommonROMRelation.view_memory h.1
  have hw:=WordHashCommonROMCounter.written_pc dataWidth budget state
    (WordHashLookupPacket.word (width (layout dataWidth budget)) (WordHashCommonROMCatalogueRun.position key))
  exact ⟨(congrFun hm (WordHashCommonROMFetch.headerAddress dataWidth budget)).trans hw,h.2⟩

theorem selected_directory (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (loaded : Loaded dataWidth state.core.memory) : Loaded dataWidth (selected dataWidth key state).1.core.memory := by
  have h:=WordHashCommonROMDirectoryReader.entry_correct dataWidth key state base loaded
  have hm:=WordHashCommonROMRelation.view_memory h.1
  unfold selected
  rw [hm]
  exact header_preserves dataWidth state _ loaded

theorem selected_ROM (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (directory : Loaded dataWidth state.core.memory)
    (loaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget (selected dataWidth key state).1.core.memory 0 WordHashCommonROMInstall.nativeCode := by
  have h:=WordHashCommonROMDirectoryReader.entry_correct dataWidth key state base directory
  have hm:=WordHashCommonROMRelation.view_memory h.1
  unfold selected
  rw [hm]
  have room : 0+WordHashCommonROMInstall.nativeCode.length≤WordHashCommonPlanCatalogue.capacity := by
    have h:=WordHashCommonROMInstall.nativeCode_length
    omega
  exact WordHashCommonROMCounter.written_image dataWidth 0 _ state _ room loaded

theorem loop_directory (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (stored : state.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=
      WordHashLookupPacket.word (width (layout dataWidth budget)) (WordHashCommonROMCatalogueRun.position key))
    (fuel : (state.core.registers .fuel).val=(WordHashCommonPlanCatalogue.code key).length)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode)
    (directory : Loaded dataWidth state.core.memory) :
    Loaded dataWidth (WordHashCommonROMLoop.profile dataWidth budget state).1.core.memory := by
  apply loaded_transport dataWidth state.core.memory _ _ directory
  intro slot hs
  exact WordHashCommonROMPlanLoop.loop_extra dataWidth (WordHashCommonROMCatalogueRun.position key)
    (WordHashCommonPlanCatalogue.code key) state base stored fuel (WordHashCommonROMCatalogueRun.position_room key)
    (WordHashCommonROMCatalogueRun.actual_loaded dataWidth key state.core.memory rom)
    (WordHashCommonROMStoreSafety.family_safe dataWidth budget key state base) _
    (WordHashCommonROMDirectoryIndex.slot_extra dataWidth slot hs)
    (WordHashCommonROMDirectoryIndex.slot_ne_header dataWidth slot hs)

end DynamicLexBFS.WordHashCommonROMDirectoryLifetime
