module
public import WordHashCommonROMDirectoryCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMSourceMemory
open WordHashCommonROMLayout (layout budget)
open WordHashCommonLayout (width)
open WordHashCommonMetadataMachine (State)
open WordHashCommonFamily (Entry)
open WordHashCommonPlanCatalogue (code)

theorem plan_ready (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget)) :
    WordHashCommonLoaderPlan.execute (code key) state=
      WordHashCommonMetadataMachine.execute
        (WordHashCommonRawReady.ready (layout dataWidth budget) (WordHashCommonSourceTemplate.family key)) state := by
  have fits : WordHashCommonRawCompile.size (WordHashCommonSourceTemplate.family key)<2^(layout dataWidth budget).addressWidth := by
    rw [WordHashCommonRawCompile.family_size]
    exact WordHashCommonROMLayout.source_fits dataWidth budget key
  exact WordHashCommonLoaderPlan.ready_execute (layout dataWidth budget) (WordHashCommonSourceTemplate.family key) state fits

theorem installed_memory (dataWidth : Nat) (key : Entry) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.mask=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth-1))
    (directory : WordHashCommonROMDirectoryIndex.Loaded dataWidth state.core.memory)
    (rom : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory 0 WordHashCommonROMInstall.nativeCode) :
    (WordHashCommonROMDirectoryCall.invoke dataWidth key state).1.core.memory=
      WordHashCommonRAM.write
        (WordHashCommonInvoke.ready (layout dataWidth budget)
          (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source key)) state.core.memory)
        (WordHashCommonROMFetch.headerAddress dataWidth budget)
        (WordHashLookupPacket.word (width (layout dataWidth budget))
          (WordHashCommonROMCatalogueRun.position key+(code key).length)) := by
  have hm:=WordHashCommonROMRelation.view_memory
    (WordHashCommonROMDirectoryCall.invoke_correct_cost dataWidth key state base directory rom).1
  have hr:=WordHashCommonRawReady.ready_correct (layout dataWidth budget)
    (WordHashCommonSourceTemplate.family key) state
    (by rw [WordHashCommonRawCompile.family_size];exact WordHashCommonROMLayout.source_fits dataWidth budget key) base mask
  rw [WordHashCommonSourceTemplate.family_specializes] at hr
  rw [hm]
  change WordHashCommonRAM.write (WordHashCommonLoaderPlan.execute (code key) state).1.core.memory _ _=_
  rw [plan_ready,hr.1]
  rfl

theorem source_room (dataWidth : Nat) (key : Entry) :
    WordHashCodeCompile.size (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source key))≤
      (layout dataWidth budget).length := by
  rw [WordHashCommonSource.compiled_size]
  exact WordHashCommonFamily.source_size key

theorem source_fits (dataWidth : Nat) (key : Entry) :
    WordHashCodeCompile.size (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source key))<
      2^(layout dataWidth budget).addressWidth := by
  rw [WordHashCommonSource.compiled_size]
  exact WordHashCommonROMLayout.source_fits dataWidth budget key

end DynamicLexBFS.WordHashCommonROMSourceMemory
