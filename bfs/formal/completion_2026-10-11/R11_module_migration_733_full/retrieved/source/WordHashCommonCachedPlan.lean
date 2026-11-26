module
public import WordHashCommonPlanCatalogue

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonCachedPlan
open WordHashLookupPacket (word)
open WordHashCommonLayout (width)
open WordHashCommonFamily (Entry)
open WordHashCommonPlanCatalogue (code catalogue select)

structure State (dataWidth : Nat) where
  machine : WordHashCommonMetadataMachine.State (WordHashCommonFamily.layout dataWidth)
  table : List (Entry × List WordHashCommonLoaderPlan.Op)

def prepare (dataWidth : Nat) (machine : WordHashCommonMetadataMachine.State (WordHashCommonFamily.layout dataWidth)) : State dataWidth :=
  ⟨(WordHashCommonMetadataMachine.start (WordHashCommonFamily.layout dataWidth) machine).1,catalogue⟩

-- This is a functional read-only cache. Initialization/building/storage of
-- the catalogue is not included in the emitted native-event counter.
structure Result (dataWidth : Nat) where
  state : State dataWidth
  nativeEvents : Nat
  rowTests : Nat

def invoke (dataWidth : Nat) (entry : Entry) (state : State dataWidth) : Result dataWidth :=
  let selected:=select entry state.table
  let installed:=WordHashCommonLoaderPlan.execute selected.1 state.machine
  let called:=WordHashCommonPrimitiveLoop.profile (WordHashCommonFamily.layout dataWidth) installed.1.core
  ⟨⟨{installed.1 with core:=called.1},state.table⟩,installed.2.length+called.2,selected.2⟩

theorem table_preserved (dataWidth : Nat) (entry : Entry) (state : State dataWidth) :
    (invoke dataWidth entry state).state.table=state.table := rfl

theorem comparisons_bound (dataWidth : Nat) (entry : Entry) (state : State dataWidth) :
    (invoke dataWidth entry state).rowTests≤state.table.length := WordHashCommonPlanCatalogue.select_bound entry state.table

theorem installed_matches (dataWidth : Nat) (entry : Entry) (state : State dataWidth) (pin : state.table=catalogue) :
    WordHashCommonLoaderPlan.execute (select entry state.table).1 state.machine=
      WordHashCommonMetadataMachine.execute
        (WordHashCommonRawReady.ready (WordHashCommonFamily.layout dataWidth) (WordHashCommonSourceTemplate.family entry)) state.machine := by
  rw [pin,WordHashCommonPlanCatalogue.catalogue_select]
  have fits : WordHashCommonRawCompile.size (WordHashCommonSourceTemplate.family entry)<
      2^(WordHashCommonFamily.layout dataWidth).addressWidth := by
    rw [WordHashCommonRawCompile.family_size]
    exact WordHashCommonFamily.source_fits dataWidth entry
  exact WordHashCommonLoaderPlan.ready_execute (WordHashCommonFamily.layout dataWidth) _ state.machine fits

theorem invoke_matches (dataWidth : Nat) (entry : Entry) (state : State dataWidth) (pin : state.table=catalogue) :
    (invoke dataWidth entry state).state.machine=
      (WordHashCommonRawReady.warm (WordHashCommonFamily.layout dataWidth) (WordHashCommonSourceTemplate.family entry) state.machine).1 ∧
    (invoke dataWidth entry state).nativeEvents=
      (WordHashCommonRawReady.warm (WordHashCommonFamily.layout dataWidth) (WordHashCommonSourceTemplate.family entry) state.machine).2 := by
  have hi:=installed_matches dataWidth entry state pin
  dsimp only [invoke,WordHashCommonRawReady.warm]
  rw [hi]
  exact ⟨rfl,rfl⟩

theorem family_correct_cost (dataWidth : Nat) (entry : Entry) (state : State dataWidth)
    (logical : WordHashCommonRAM.Typed (WordHashCommonFamily.layout dataWidth))
    (h : WordHashCommonRAM.Rep (WordHashCommonFamily.layout dataWidth) state.machine.core.memory logical)
    (pin : state.table=catalogue)
    (base : state.machine.base=word (width (WordHashCommonFamily.layout dataWidth)) (2^dataWidth))
    (mask : state.machine.mask=word (width (WordHashCommonFamily.layout dataWidth)) (2^dataWidth-1)) :
    WordHashCommonFrontends.project (WordHashCommonFamily.layout dataWidth) (invoke dataWidth entry state).state.machine.core.memory=
      (WordHashCommonSource.reference (WordHashCommonFamily.source entry) logical.core.store).1 ∧
    (invoke dataWidth entry state).state.machine.base=state.machine.base ∧
    (invoke dataWidth entry state).state.machine.mask=state.machine.mask ∧
    (invoke dataWidth entry state).nativeEvents≤WordHashCommonGeneratedCall.allowance ∧
    (invoke dataWidth entry state).rowTests≤49 ∧
    (invoke dataWidth entry state).state.table=catalogue := by
  have same:=invoke_matches dataWidth entry state pin
  have hc:=WordHashCommonRawReady.family_correct_cost dataWidth entry state.machine logical h base mask
  rw [same.1,same.2]
  exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2,by simpa only [pin,WordHashCommonPlanCatalogue.catalogue_length] using comparisons_bound dataWidth entry state,by rw [table_preserved,pin]⟩

theorem initialized_catalogue (dataWidth : Nat) (machine : WordHashCommonMetadataMachine.State (WordHashCommonFamily.layout dataWidth)) :
    (prepare dataWidth machine).table=catalogue := rfl

theorem initialized_correct_cost (dataWidth : Nat) (entry : Entry)
    (machine : WordHashCommonMetadataMachine.State (WordHashCommonFamily.layout dataWidth))
    (logical : WordHashCommonRAM.Typed (WordHashCommonFamily.layout dataWidth))
    (h : WordHashCommonRAM.Rep (WordHashCommonFamily.layout dataWidth) machine.core.memory logical) :
    WordHashCommonFrontends.project (WordHashCommonFamily.layout dataWidth)
      (invoke dataWidth entry (prepare dataWidth machine)).state.machine.core.memory=
        (WordHashCommonSource.reference (WordHashCommonFamily.source entry) logical.core.store).1 ∧
    (invoke dataWidth entry (prepare dataWidth machine)).state.machine.base=
      word (width (WordHashCommonFamily.layout dataWidth)) (2^dataWidth) ∧
    (invoke dataWidth entry (prepare dataWidth machine)).state.machine.mask=
      word (width (WordHashCommonFamily.layout dataWidth)) (2^dataWidth-1) ∧
    (invoke dataWidth entry (prepare dataWidth machine)).nativeEvents≤WordHashCommonGeneratedCall.allowance ∧
    (invoke dataWidth entry (prepare dataWidth machine)).rowTests≤49 ∧
    (invoke dataWidth entry (prepare dataWidth machine)).state.table=catalogue := by
  have hi:=WordHashCommonMetadataMachine.initialized (WordHashCommonFamily.layout dataWidth) machine
  have hr : WordHashCommonRAM.Rep (WordHashCommonFamily.layout dataWidth) (prepare dataWidth machine).machine.core.memory logical := by
    change WordHashCommonRAM.Rep _ (WordHashCommonMetadataMachine.start _ machine).1.core.memory logical
    rw [hi.1]
    exact h
  have hc:=family_correct_cost dataWidth entry (prepare dataWidth machine) logical hr rfl hi.2.1 hi.2.2.1
  exact ⟨hc.1,hc.2.1.trans hi.2.1,hc.2.2.1.trans hi.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2⟩

end DynamicLexBFS.WordHashCommonCachedPlan
