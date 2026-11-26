module
public import WordHashCommonROMDirectoryLifetime

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMDirectoryCall
open WordHashCommonROMLayout (layout budget)
open WordHashCommonLayout (Layout width)
open WordHashCommonMetadataMachine (State)
open WordHashCommonROMDirectoryLifetime (selected)
open WordHashCommonPlanCatalogue (code)
open WordHashCommonROMCatalogueRun (position)

def finish {cfg : Layout} (chosen : State cfg × List WordHashCommonPrimitive.Event) (returned : State cfg × Nat) : State cfg × Nat :=
  (returned.1,chosen.2.length+returned.2)

theorem finish_state {cfg : Layout} (chosen : State cfg × List WordHashCommonPrimitive.Event) (returned : State cfg × Nat) :
    (finish chosen returned).1=returned.1 := by rfl

theorem finish_count {cfg : Layout} (chosen : State cfg × List WordHashCommonPrimitive.Event) (returned : State cfg × Nat) :
    (finish chosen returned).2=chosen.2.length+returned.2 := by rfl

def invoke (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) :=
  let chosen:=selected dataWidth key state
  let returned:=WordHashCommonROMLoop.profile dataWidth budget chosen.1
  finish chosen returned

theorem invoke_state (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) :
    (invoke dataWidth key state).1=(WordHashCommonROMLoop.profile dataWidth budget (selected dataWidth key state).1).1 :=
  finish_state (selected dataWidth key state) (WordHashCommonROMLoop.profile dataWidth budget (selected dataWidth key state).1)

theorem invoke_count (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) :
    (invoke dataWidth key state).2=(selected dataWidth key state).2.length+
      (WordHashCommonROMLoop.profile dataWidth budget (selected dataWidth key state).1).2 :=
  finish_count (selected dataWidth key state) (WordHashCommonROMLoop.profile dataWidth budget (selected dataWidth key state).1)

theorem invoke_matches (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode) :
    WordHashCommonROMRelation.Match dataWidth (invoke dataWidth key state).1
      (WordHashCommonLoaderPlan.execute (code key) state).1 ∧
    (invoke dataWidth key state).1.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=
      WordHashLookupPacket.word (width (layout dataWidth budget)) (position key+(code key).length) := by
  have hs:=WordHashCommonROMDirectoryLifetime.selected_match dataWidth key state base directory
  have hc:=WordHashCommonROMDirectoryLifetime.selected_control dataWidth key state base directory
  have hr:=WordHashCommonROMDirectoryLifetime.selected_ROM dataWidth key state base directory rom
  have hb : (selected dataWidth key state).1.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth) := hs.base.trans base
  have hl:=WordHashCommonROMCatalogueRun.actual_loaded dataWidth key (selected dataWidth key state).1.core.memory hr
  have ht:=WordHashCommonROMPlanLoop.loop_matches dataWidth (position key) (code key) (selected dataWidth key state).1
    hb hc.1 hc.2 (WordHashCommonROMCatalogueRun.position_room key) hl
    (WordHashCommonROMStoreSafety.family_safe dataWidth budget key (selected dataWidth key state).1 hb)
  rw [invoke_state,←WordHashCommonROMPlanLoop.result_eq dataWidth (selected dataWidth key state).1]
  exact ⟨WordHashCommonROMRelation.trans ht.1
    (WordHashCommonROMRelation.execute_match (code key) (selected dataWidth key state).1 state hs),ht.2⟩

theorem invoke_correct_cost (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode) :
    WordHashCommonROMObservation.view (invoke dataWidth key state).1=
      WordHashCommonROMObservation.view (WordHashCommonROMCounter.written dataWidth budget
        (WordHashCommonLoaderPlan.execute (code key) state).1
        (WordHashLookupPacket.word (width (layout dataWidth budget)) (position key+(code key).length))) ∧
    (invoke dataWidth key state).2≤46*(code key).length+17 := by
  have hs:=invoke_matches dataWidth key state base directory rom
  constructor
  · exact WordHashCommonROMRelation.complete _ _ _ hs.1 hs.2
  · have hc:=WordHashCommonROMDirectoryLifetime.selected_control dataWidth key state base directory
    have bound:=WordHashCommonROMLoop.profile_bound dataWidth budget (selected dataWidth key state).1
    rw [hc.2] at bound
    rw [invoke_count,WordHashCommonROMDirectoryLifetime.selected_count]
    omega

theorem invoke_ROM (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget (invoke dataWidth key state).1.core.memory 0 WordHashCommonROMInstall.nativeCode := by
  have hs:=WordHashCommonROMDirectoryLifetime.selected_match dataWidth key state base directory
  have hc:=WordHashCommonROMDirectoryLifetime.selected_control dataWidth key state base directory
  have hr:=WordHashCommonROMDirectoryLifetime.selected_ROM dataWidth key state base directory rom
  rw [invoke_state]
  exact WordHashCommonROMCatalogueRun.family_ROM_preserved dataWidth key (selected dataWidth key state).1
    (hs.base.trans base) hc.1 hc.2 hr

theorem invoke_directory (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode) :
    WordHashCommonROMDirectoryIndex.Loaded dataWidth (invoke dataWidth key state).1.core.memory := by
  have hs:=WordHashCommonROMDirectoryLifetime.selected_match dataWidth key state base directory
  have hc:=WordHashCommonROMDirectoryLifetime.selected_control dataWidth key state base directory
  have hr:=WordHashCommonROMDirectoryLifetime.selected_ROM dataWidth key state base directory rom
  have hd:=WordHashCommonROMDirectoryLifetime.selected_directory dataWidth key state base directory
  rw [invoke_state]
  exact WordHashCommonROMDirectoryLifetime.loop_directory dataWidth key (selected dataWidth key state).1
    (hs.base.trans base) hc.1 hc.2 hr hd

theorem step_mask (cfg : Layout) (op : WordHashCommonLoaderPlan.Op) (state : State cfg) :
    (WordHashCommonLoaderPlan.step op state).mask=state.mask := by cases op <;> rfl

theorem execute_mask (cfg : Layout) (ops : List WordHashCommonLoaderPlan.Op) (state : State cfg) :
    (WordHashCommonLoaderPlan.execute ops state).1.mask=state.mask := by
  induction ops generalizing state with
  | nil => rfl
  | cons op rest ih => simp only [WordHashCommonLoaderPlan.execute,ih,step_mask]

theorem invoke_cache (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode) :
    (invoke dataWidth key state).1.base=state.base ∧ (invoke dataWidth key state).1.mask=state.mask := by
  have h:=(invoke_matches dataWidth key state base directory rom).1
  exact ⟨h.base.trans (WordHashCommonROMStoreSafety.execute_base _ _ state),h.mask.trans (execute_mask _ _ state)⟩

theorem initialized_call (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State (layout dataWidth budget)) :
    (invoke dataWidth key (WordHashCommonROMDirectoryInitialize.profile dataWidth state).1).2≤46*(code key).length+17 :=
  (invoke_correct_cost dataWidth key (WordHashCommonROMDirectoryInitialize.profile dataWidth state).1
    (WordHashCommonROMDirectoryInitialize.initialized_metadata dataWidth state).1
    (WordHashCommonROMDirectoryInitialize.initialized_directory dataWidth state)
    (WordHashCommonROMDirectoryInitialize.initialized_ROM dataWidth state)).2

end DynamicLexBFS.WordHashCommonROMDirectoryCall
