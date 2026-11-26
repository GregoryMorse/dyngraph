module
public import WordHashCommonBackendUnlinkAdvanceProof
public import WordHashCommonBackendDepthTest

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkControl
open WordHashLookupPacket (Word word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendDepth (State Rep)
open WordHashCommonBackendCore (fuel)

def Ready (dataWidth : Nat) (state : State dataWidth) : Prop :=
  WordHashCommonBackendRepresentation.Cache dataWidth state.backend ∧ ∃ physical depth,Rep dataWidth state physical depth

abbrev Live (dataWidth : Nat) := {state : State dataWidth // Ready dataWidth state}

def moved (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) : State dataWidth × Nat :=
  let result:=WordHashCommonBackendUnlinkFlow.advance dataWidth base state.backend
  ({state with backend:=result.1},result.2)

theorem moved_refines (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (h : Rep dataWidth state physical depth) (cache : WordHashCommonBackendRepresentation.Cache dataWidth state.backend) :
    WordHashCommonBackendUnlinkAdvance.Matches dataWidth (moved dataWidth base state).1.backend
      (WordHashUnlinkMachine.advance base.val physical) ∧
    (moved dataWidth base state).1.depth=state.depth ∧
    WordHashCommonBackendRepresentation.Cache dataWidth (moved dataWidth base state).1.backend ∧
    (moved dataWidth base state).2≤2*WordHashCommonROMNativeCall.allowance+326 := by
  have hr:=WordHashCommonBackendUnlinkAdvanceProof.advance_refines dataWidth base state.backend physical h.1 cache
  exact ⟨hr.1,rfl,hr.2⟩

theorem moved_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) (h : Ready dataWidth state) :
    Ready dataWidth (moved dataWidth base state).1 := by
  obtain ⟨cache,physical,depth,hr⟩:=h
  have hs:=moved_refines dataWidth base state physical depth hr cache
  cases ha : WordHashUnlinkMachine.advance base.val physical with
  | halt result =>
    rw [ha] at hs
    exact ⟨hs.2.2.1,result,depth,⟨hs.1.1,hs.2.1.trans hr.2⟩⟩
  | more result =>
    rw [ha] at hs
    exact ⟨hs.2.2.1,result,depth,⟨hs.1.1,hs.2.1.trans hr.2⟩⟩

def tested (dataWidth : Nat) (state : State dataWidth) : (State dataWidth × Bool) × Nat :=
  let checked:=WordHashCommonBackendLookupControl.testTag dataWidth state.backend
  (({state with backend:=checked.1.1},checked.1.2),checked.2)

theorem tested_ready (dataWidth : Nat) (state : State dataWidth) (h : Ready dataWidth state) :
    Ready dataWidth (tested dataWidth state).1.1 := by
  obtain ⟨cache,physical,depth,hr⟩:=h
  have hs:=WordHashCommonBackendLookupControl.test_snapshot dataWidth state.backend
  exact ⟨WordHashCommonBackendSnapshot.transport_cache cache hs,physical,depth,
    ⟨WordHashCommonBackendCore.snapshot_core physical hr.1 hs,hr.2⟩⟩

def round (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : (Live dataWidth × Bool) × Nat :=
  let before:=moved dataWidth base state.val
  let checked:=tested dataWidth before.1
  ((⟨checked.1.1,tested_ready dataWidth before.1 (moved_ready dataWidth base state.val state.property)⟩,checked.1.2),before.2+checked.2)

def RoundRep (dataWidth : Nat) (result : (Live dataWidth × Bool) × Nat) (depth : Word dataWidth) : WordHashUnlinkMachine.Decision dataWidth → Prop
  | .halt physical => Rep dataWidth result.1.1.val physical depth ∧ result.1.2=true
  | .more physical => Rep dataWidth result.1.1.val physical depth ∧ result.1.2=false

theorem round_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    RoundRep dataWidth (round dataWidth base state) depth (WordHashUnlinkMachine.advance base.val physical) ∧
    (round dataWidth base state).2≤2*WordHashCommonROMNativeCall.allowance+328 := by
  have hs:=moved_refines dataWidth base state.val physical depth h state.property.1
  have snap:=WordHashCommonBackendLookupControl.test_snapshot dataWidth (moved dataWidth base state.val).1.backend
  have hc:=WordHashCommonBackendLookupControl.test_count dataWidth (moved dataWidth base state.val).1.backend
  refine ⟨?_,?_⟩
  · cases ha : WordHashUnlinkMachine.advance base.val physical with
    | halt result =>
      rw [ha] at hs
      refine ⟨⟨WordHashCommonBackendCore.snapshot_core result hs.1.1 snap,hs.2.1.trans h.2⟩,?_⟩
      change (WordHashCommonBackendLookupControl.testTag dataWidth (moved dataWidth base state.val).1.backend).1.2=true
      rw [WordHashCommonBackendLookupControl.test_flag,hs.1.2,
        WordHashCommonCode.small_value (layout dataWidth budget) 0 (by decide)]
      rfl
    | more result =>
      rw [ha] at hs
      refine ⟨⟨WordHashCommonBackendCore.snapshot_core result hs.1.1 snap,hs.2.1.trans h.2⟩,?_⟩
      change (WordHashCommonBackendLookupControl.testTag dataWidth (moved dataWidth base state.val).1.backend).1.2=false
      rw [WordHashCommonBackendLookupControl.test_flag,hs.1.2,
        WordHashCommonCode.small_value (layout dataWidth budget) 1 (by decide)]
      rfl
  · change (moved dataWidth base state.val).2+(WordHashCommonBackendLookupControl.testTag dataWidth (moved dataWidth base state.val).1.backend).2≤_
    omega

theorem round_decreases (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (continuing : ¬(round dataWidth base state).1.2=true) :
    fuel dataWidth (round dataWidth base state).1.1.val.backend<fuel dataWidth state.val.backend := by
  obtain ⟨_,physical,depth,hr⟩:=state.property
  have hs:=(round_refines dataWidth base state physical depth hr).1
  cases ha : WordHashUnlinkMachine.advance base.val physical with
  | halt result =>
    rw [ha] at hs
    exact False.elim (continuing hs.2)
  | more result =>
    rw [ha] at hs
    have before:=WordHashCommonBackendCore.fuel_matches dataWidth state.val.backend physical hr.1
    have after:=WordHashCommonBackendCore.fuel_matches dataWidth (round dataWidth base state).1.1.val.backend result hs.1.1
    have hd:=WordHashUnlinkMachine.more_fuel base.val physical result ha
    omega

def increment (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Nat :=
  let next:=WordHashCommonBackendDepth.execute (WordHashCommonBackendDepth.bump dataWidth true) state.val
  let valid : Ready dataWidth next.1 := by
    obtain ⟨cache,physical,depth,hr⟩:=state.property
    have hs:=WordHashCommonBackendDepth.bump_refines dataWidth true state.val physical depth hr cache
    exact ⟨hs.2,physical,word dataWidth (depth.val+1),hs.1⟩
  (⟨next.1,valid⟩,next.2)

theorem increment_refines (dataWidth : Nat) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    Rep dataWidth (increment dataWidth state).1.val physical (word dataWidth (depth.val+1)) :=
  (WordHashCommonBackendDepth.bump_refines dataWidth true state.val physical depth h state.property.1).1

theorem increment_fuel (dataWidth : Nat) (state : Live dataWidth) :
    fuel dataWidth (increment dataWidth state).1.val.backend=fuel dataWidth state.val.backend := by
  have hs:=WordHashCommonBackendSnapshot.snapshot_memory (WordHashCommonBackendDepth.bump_snapshot dataWidth true state.val)
  change fuel dataWidth (WordHashCommonBackendDepth.execute (WordHashCommonBackendDepth.bump dataWidth true) state.val).1.backend=fuel dataWidth state.val.backend
  unfold fuel
  rw [hs]

theorem increment_count (dataWidth : Nat) (state : Live dataWidth) : (increment dataWidth state).2=6 :=
  WordHashCommonBackendDepth.bump_count dataWidth true state.val

end DynamicLexBFS.WordHashCommonBackendUnlinkControl
