module
public import WordHashCommonROMSourceStage

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMNativeCall
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonFamily (Entry)
open WordHashCommonPlanCatalogue (code)

def finish {cfg : Layout} (installed : State cfg × Nat) (called : WordHashCommonPrimitive.Machine cfg × Nat) : State cfg × Nat :=
  ({installed.1 with core:=called.1},installed.2+called.2)

theorem finish_memory {cfg : Layout} (installed : State cfg × Nat) (called : WordHashCommonPrimitive.Machine cfg × Nat) :
    (finish installed called).1.core.memory=called.1.memory := rfl

theorem finish_base {cfg : Layout} (installed : State cfg × Nat) (called : WordHashCommonPrimitive.Machine cfg × Nat) :
    (finish installed called).1.base=installed.1.base := rfl

theorem finish_mask {cfg : Layout} (installed : State cfg × Nat) (called : WordHashCommonPrimitive.Machine cfg × Nat) :
    (finish installed called).1.mask=installed.1.mask := rfl

theorem finish_count {cfg : Layout} (installed : State cfg × Nat) (called : WordHashCommonPrimitive.Machine cfg × Nat) :
    (finish installed called).2=installed.2+called.2 := rfl

def invoke (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget)) : State (layout dataWidth budget) × Nat :=
  let installed:=WordHashCommonROMDirectoryCall.invoke dataWidth key state
  let called:=WordHashCommonPrimitiveLoop.profile (layout dataWidth budget) installed.1.core
  finish installed called

theorem invoke_memory (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget)) :
    (invoke dataWidth key state).1.core.memory=
      (WordHashCommonPrimitiveLoop.profile (layout dataWidth budget) (WordHashCommonROMDirectoryCall.invoke dataWidth key state).1.core).1.memory :=
  finish_memory _ _

theorem invoke_base (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget)) :
    (invoke dataWidth key state).1.base=(WordHashCommonROMDirectoryCall.invoke dataWidth key state).1.base := finish_base _ _

theorem invoke_mask (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget)) :
    (invoke dataWidth key state).1.mask=(WordHashCommonROMDirectoryCall.invoke dataWidth key state).1.mask := finish_mask _ _

theorem invoke_count (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget)) :
    (invoke dataWidth key state).2=(WordHashCommonROMDirectoryCall.invoke dataWidth key state).2+
      (WordHashCommonPrimitiveLoop.profile (layout dataWidth budget) (WordHashCommonROMDirectoryCall.invoke dataWidth key state).1.core).2 := finish_count _ _

theorem source_stage (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical)
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth budget)) (2^dataWidth-1))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode) :
    WordHashCommonRAM.Rep (layout dataWidth budget)
      (WordHashCommonPrimitiveLoop.profile (layout dataWidth budget) (WordHashCommonROMDirectoryCall.invoke dataWidth key state).1.core).1.memory
      ⟨WordHashCompiledBody.run (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source key)) logical.core,
        word (layout dataWidth budget).addressWidth (WordHashCodeCompile.size (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source key)))⟩ ∧
    (WordHashCommonPrimitiveLoop.profile (layout dataWidth budget) (WordHashCommonROMDirectoryCall.invoke dataWidth key state).1.core).2≤
      87*(WordHashCompiledBody.selected (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source key)) logical.core).2+8 ∧
    (∀ address : Word (width (layout dataWidth budget)),WordHashCommonLayout.past (layout dataWidth budget)≤address.val →
      (WordHashCommonPrimitiveLoop.profile (layout dataWidth budget) (WordHashCommonROMDirectoryCall.invoke dataWidth key state).1.core).1.memory address=
        (WordHashCommonROMDirectoryCall.invoke dataWidth key state).1.core.memory address) :=
  WordHashCommonROMSourceStage.stage_correct_cost_frame dataWidth _ state.core.memory logical h _ _
    (WordHashCommonROMSourceMemory.installed_memory dataWidth key state base mask directory rom)
    (WordHashCommonROMSourceMemory.source_room dataWidth key) (WordHashCommonROMSourceMemory.source_fits dataWidth key)

theorem invoke_correct_cost (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical)
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth budget)) (2^dataWidth-1))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode) :
    WordHashCommonRAM.Rep (layout dataWidth budget) (invoke dataWidth key state).1.core.memory
      ⟨WordHashCompiledBody.run (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source key)) logical.core,
        word (layout dataWidth budget).addressWidth (WordHashCodeCompile.size (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source key)))⟩ ∧
    (invoke dataWidth key state).1.base=state.base ∧ (invoke dataWidth key state).1.mask=state.mask ∧
    (invoke dataWidth key state).2≤46*(code key).length+
      87*(WordHashCompiledBody.selected (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source key)) logical.core).2+25 := by
  have stage:=source_stage dataWidth key state logical h base mask directory rom
  have cache:=WordHashCommonROMDirectoryCall.invoke_cache dataWidth key state base directory rom
  refine ⟨?_,?_,?_,?_⟩
  · rw [invoke_memory]
    exact stage.1
  · rw [invoke_base]
    exact cache.1
  · rw [invoke_mask]
    exact cache.2
  · have loader:=(WordHashCommonROMDirectoryCall.invoke_correct_cost dataWidth key state base directory rom).2
    rw [invoke_count]
    omega

theorem invoke_reference (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical)
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth budget)) (2^dataWidth-1))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode) :
    WordHashCommonFrontends.project (layout dataWidth budget) (invoke dataWidth key state).1.core.memory=
      (WordHashCommonSource.reference (WordHashCommonFamily.source key) logical.core.store).1 := by
  have hp:=WordHashCommonFrontends.project_rep (invoke_correct_cost dataWidth key state logical h base mask directory rom).1
  have hi:=WordHashCommonFrontends.invoke_project (layout dataWidth budget) _ state.core.memory logical h
    (WordHashCommonROMSourceMemory.source_room dataWidth key) (WordHashCommonROMSourceMemory.source_fits dataWidth key)
  have hs:=WordHashCommonSource.native_correct (layout dataWidth budget) (WordHashCommonFamily.source key)
    state.core.memory logical h (WordHashCommonFamily.source_scratch key) (WordHashCommonFamily.source_size key)
    (WordHashCommonROMLayout.source_fits dataWidth budget key)
  exact hp.trans (hi.symm.trans hs)

theorem invoke_extra (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical)
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth budget)) (2^dataWidth-1))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode)
    (address : Word (width (layout dataWidth budget))) (extra : WordHashCommonLayout.past (layout dataWidth budget)≤address.val)
    (different : address≠WordHashCommonROMFetch.headerAddress dataWidth budget) :
    (invoke dataWidth key state).1.core.memory address=state.core.memory address := by
  rw [invoke_memory,(source_stage dataWidth key state logical h base mask directory rom).2.2 address extra]
  rw [(WordHashCommonROMDirectoryCall.invoke_matches dataWidth key state base directory rom).1.memory address different]
  exact WordHashCommonROMReadOnly.execute_extra (layout dataWidth budget) (code key) state
    (WordHashCommonROMStoreSafety.family_safe dataWidth budget key state base) address extra

theorem invoke_image (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical)
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth budget)) (2^dataWidth-1))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode)
    (pc : Nat) (ops : List WordHashCommonLoaderPlan.Op) (room : pc+ops.length≤WordHashCommonPlanCatalogue.capacity)
    (loaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory pc ops) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget (invoke dataWidth key state).1.core.memory pc ops := by
  induction ops generalizing pc with
  | nil => trivial
  | cons op rest ih =>
    simp only [List.length_cons] at room
    constructor
    · intro field hf
      rw [invoke_extra dataWidth key state logical h base mask directory rom _
        (WordHashCommonROMReadOnly.code_extra dataWidth pc field (by omega) hf)
        (WordHashCommonROMCounter.header_ne_code dataWidth pc field (by omega) hf)]
      exact loaded.1 field hf
    · exact ih (pc+1) (by omega) loaded.2

theorem invoke_ROM (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical)
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth budget)) (2^dataWidth-1))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget (invoke dataWidth key state).1.core.memory 0 WordHashCommonROMInstall.nativeCode :=
  invoke_image dataWidth key state logical h base mask directory rom 0 _
    (by rw [Nat.zero_add];have hr:=WordHashCommonROMInstall.nativeCode_length;omega) rom

theorem invoke_directory (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical)
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth budget)) (2^dataWidth-1))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode) :
    WordHashCommonROMDirectoryIndex.Loaded dataWidth (invoke dataWidth key state).1.core.memory := by
  refine WordHashCommonROMDirectoryLifetime.loaded_transport dataWidth state.core.memory _ ?_ directory
  intro slot hs
  exact invoke_extra dataWidth key state logical h base mask directory rom _
    (WordHashCommonROMDirectoryIndex.slot_extra dataWidth slot hs) (WordHashCommonROMDirectoryIndex.slot_ne_header dataWidth slot hs)

def allowance : Nat := 46*WordHashCommonPlanCatalogue.capacity+87*WordHashCommonPrimitiveCallBudget.familyWork+25

theorem uniform_cost (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical)
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth budget)) (2^dataWidth-1))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode) :
    (invoke dataWidth key state).2≤allowance := by
  have hc:=(invoke_correct_cost dataWidth key state logical h base mask directory rom).2.2.2
  have hs:=WordHashCommonPrimitiveCallBudget.selected_bound (layout dataWidth budget) (WordHashCommonFamily.source key) logical
    (WordHashCommonFamily.source_scratch key)
  change (WordHashCompiledBody.selected (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source key)) logical.core).2≤
    WordHashCommonPrimitiveCallBudget.sourceBound (WordHashCommonFamily.source key) at hs
  have hf:=WordHashCommonPrimitiveCallBudget.source_family_bound key
  have hl:=WordHashCommonPlanCatalogue.code_capacity key
  unfold allowance
  omega

theorem initialized_reference_cost (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical) :
    let initialized:=(WordHashCommonROMDirectoryInitialize.profile dataWidth state).1
    WordHashCommonFrontends.project (layout dataWidth budget) (invoke dataWidth key initialized).1.core.memory=
      (WordHashCommonSource.reference (WordHashCommonFamily.source key) logical.core.store).1 ∧
    (invoke dataWidth key initialized).2≤allowance := by
  have hr:=WordHashCommonROMDirectoryInitialize.initialized_rep dataWidth state logical h
  have hm:=WordHashCommonROMDirectoryInitialize.initialized_metadata dataWidth state
  have hd:=WordHashCommonROMDirectoryInitialize.initialized_directory dataWidth state
  have hi:=WordHashCommonROMDirectoryInitialize.initialized_ROM dataWidth state
  exact ⟨invoke_reference dataWidth key _ logical hr hm.1 hm.2 hd hi,uniform_cost dataWidth key _ logical hr hm.1 hm.2 hd hi⟩

def join {cfg : Layout} (initialized called : State cfg × Nat) : State cfg × Nat :=
  (called.1,initialized.2+called.2)

theorem join_state {cfg : Layout} (initialized called : State cfg × Nat) :
    (join initialized called).1=called.1 := rfl

theorem join_count {cfg : Layout} (initialized called : State cfg × Nat) :
    (join initialized called).2=initialized.2+called.2 := rfl

def cold (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget)) : State (layout dataWidth budget) × Nat :=
  let initialized:=WordHashCommonROMDirectoryInitialize.profile dataWidth state
  join initialized (invoke dataWidth key initialized.1)

theorem cold_state (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget)) :
    (cold dataWidth key state).1=(invoke dataWidth key (WordHashCommonROMDirectoryInitialize.profile dataWidth state).1).1 :=
  join_state _ _

theorem cold_count (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget)) :
    (cold dataWidth key state).2=(WordHashCommonROMDirectoryInitialize.profile dataWidth state).2+
      (invoke dataWidth key (WordHashCommonROMDirectoryInitialize.profile dataWidth state).1).2 := join_count _ _

theorem cold_reference_cost (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget))
    (logical : WordHashCommonRAM.Typed (layout dataWidth budget))
    (h : WordHashCommonRAM.Rep (layout dataWidth budget) state.core.memory logical) :
    WordHashCommonFrontends.project (layout dataWidth budget) (cold dataWidth key state).1.core.memory=
      (WordHashCommonSource.reference (WordHashCommonFamily.source key) logical.core.store).1 ∧
    (cold dataWidth key state).2≤6*dataWidth+8+30*WordHashCommonROMInstall.nativeCode.length+490+allowance := by
  have hc:=initialized_reference_cost dataWidth key state logical h
  constructor
  · rw [cold_state]
    exact hc.1
  · rw [cold_count,WordHashCommonROMDirectoryInitialize.initialized_count]
    exact Nat.add_le_add_left hc.2 _

end DynamicLexBFS.WordHashCommonROMNativeCall
