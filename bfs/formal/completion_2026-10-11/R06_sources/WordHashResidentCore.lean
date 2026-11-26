import WordHashResidentProducer
import WordHashSnapshotCore

set_option autoImplicit false

namespace DynamicLexBFS.WordHashResidentCore
open WordHashLookupPacket WordHashFlatControl
open WordHashWordProgram (Context)

attribute [local irreducible] WordHashFrameReadProgram.refresh

structure Outcome (width : Nat) where
  frame : Frame width
  heap : Word width → Word width
  accepted : Bool
  work : Nat
  hashes : Nat
  transfers : Nat

def single {width : Nat} (frame : Frame width) (heap : Word width → Word width) : WordHashHeapPut.State width :=
  ⟨heap,frame.head,frame.count⟩

def dual {width : Nat} (frame : Frame width) (heap : Word width → Word width) : WordHashHeapMigration.State width :=
  ⟨heap,frame.head,frame.count,frame.otherHead,frame.otherCount⟩

def singleOutput {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) : Frame width × Nat :=
  WordHashResidentIR.run ⟨bank.headCount,bank.liveCount,word width 0,word width 0⟩ (WordHashResidentLifecycle.counterCode false) frame

def dualCode : WordHashResidentIR.Code :=
  .sequence (.assign .head (.metadata .start))
    (.sequence (.assign .count (.metadata .capacity))
      (.sequence (.assign .otherHead (.metadata .initialized)) (.assign .otherCount (.metadata .live))))

def dualOutput {width : Nat} (frame : Frame width) (data : WordHashHeapMigration.State width) : Frame width × Nat :=
  WordHashResidentIR.run ⟨data.oldHead,data.oldCount,data.newHead,data.newCount⟩ dualCode frame

theorem single_output {width : Nat} (state : WordHashArenaMode.State width) (fixed : WordHashSeedFixed.Fixed width)
    (bank : WordHashHeapPut.State width) :
    (singleOutput (encode state fixed) bank).1=encode (WordHashArenaMode.singleResult state bank) fixed ∧
      (singleOutput (encode state fixed) bank).2=5 := by
  cases hl : state.layout <;>
    simp [singleOutput,WordHashResidentLifecycle.counterCode,WordHashResidentIR.run,WordHashResidentIR.evaluate,
      WordHashWordProgram.contextGet,WordHashFrameReadProgram.put,WordHashFlatControl.encode,hl,WordHashArenaMode.singleResult]

theorem dual_output {width : Nat} (state : WordHashArenaMode.State width) (fixed : WordHashSeedFixed.Fixed width)
    (data : WordHashHeapMigration.State width) :
    (dualOutput (encode state fixed) data).1=encode (WordHashArenaMode.dualResult state data) fixed ∧
      (dualOutput (encode state fixed) data).2=11 := by
  cases hl : state.layout <;>
    simp [dualOutput,dualCode,WordHashResidentIR.run,WordHashResidentIR.evaluate,
      WordHashWordProgram.contextGet,WordHashFrameReadProgram.put,WordHashFlatControl.encode,hl,WordHashArenaMode.dualResult]

theorem normalized_dual_output {width : Nat} (hw : 0<width) (state : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) (data : WordHashHeapMigration.State width) :
    let installed:=dualOutput (encode state fixed) data
    let retired:=WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode installed.1
    retired.1=encode (WordHashWordArenaCore.normalize (WordHashArenaMode.dualResult state data)).1 fixed ∧
      data.memory=(WordHashWordArenaCore.normalize (WordHashArenaMode.dualResult state data)).1.arena.memory ∧
      installed.2=11 ∧ retired.2≤34 := by
  have hi:=dual_output state fixed data
  dsimp only
  refine ⟨?_,?_,hi.2,WordHashResidentLifecycle.normalize_work _ _⟩
  · rw [hi.1,WordHashResidentLifecycle.normalize_encoded hw,
      (WordHashWordArenaCore.normalize_refinement _).1]
  · rw [(WordHashWordArenaCore.normalize_refinement _).1,WordHashResidentPreparation.normalize_memory]
    rfl

def execute {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) : Outcome width :=
  let normalized:=WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame
  let current:=normalized.1
  let program:=WordHashSnapshotErase.program width
  let overhead:=normalized.2+4
  if current.tag.val=1 then
    let changed:=match edit with
      | .put key value => WordHashSnapshotControl.scheduledPut program limit current (dual current heap) scratch key value
      | .erase key => WordHashSnapshotControl.scheduledErase program limit current (dual current heap) scratch key
    let installed:=dualOutput current changed.state
    let retired:=WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode installed.1
    ⟨retired.1,changed.state.memory,changed.accepted,overhead+24+changed.work+installed.2+retired.2+8,changed.hashes,changed.transfers⟩
  else match edit with
    | .put key value =>
      let placed:=WordHashSnapshotControl.put program limit current false (single current heap) scratch key value
      let work:=overhead+30+placed.work+4+4+8
      match WordHashWordPut.value placed with
      | none =>
        let bank:=WordHashWordInsert.result placed.machine
        let installed:=singleOutput current bank
        ⟨installed.1,bank.memory,false,work+installed.2,1,0⟩
      | some bank =>
        let installed:=singleOutput current bank
        ⟨installed.1,bank.memory,true,work+installed.2,1,0⟩
    | .erase key =>
      let removed:=WordHashSnapshotControl.erase program limit current false (single current heap) scratch key
      let installed:=singleOutput current removed.1.bank
      ⟨installed.1,removed.1.bank.memory,true,overhead+30+removed.1.work+4+8+installed.2,removed.2,0⟩

def Refines {width : Nat} (actual : Outcome width) (old : WordHashMeasuredController.Outcome width)
    (fixed : WordHashSeedFixed.Fixed width) : Prop :=
  actual.frame=encode old.state fixed ∧ actual.heap=old.state.arena.memory ∧
    actual.accepted=old.accepted ∧ actual.hashes=old.hashes ∧ actual.transfers=old.transfers ∧
    actual.work≤old.work+80

theorem execute_refinement {width : Nat} (hw : 0<width) (limit : Word width) (state : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) (scratch : Packet width) (edit : WordHashResizeMode.Edit width) :
    Refines (execute limit (encode state fixed) state.arena.memory scratch edit)
      (WordHashSnapshotCore.core limit state fixed scratch edit) fixed := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (Nat.one_lt_two_pow_iff.mpr (by omega : width≠0))
  have hn:=WordHashResidentLifecycle.normalize_encoded hw (WordHashResidentPreparation.emptyContext width) state fixed
  rw [←(WordHashWordArenaCore.normalize_refinement state).1] at hn
  have hb:=WordHashResidentLifecycle.normalize_work (WordHashResidentPreparation.emptyContext width) (encode state fixed)
  dsimp only [WordHashFlatControl.encode] at hb
  have hm:=WordHashResidentPreparation.normalize_memory state
  rw [←(WordHashWordArenaCore.normalize_refinement state).1] at hm
  unfold execute WordHashSnapshotCore.core
  dsimp only
  rw [hn,←hm]
  generalize he : (WordHashWordArenaCore.normalize state).1=current
  cases hl : current.layout with
  | single cap hash slot =>
    simp only [WordHashFlatControl.encode,hl,h0,show ¬(0=1) by decide,ite_false]
    cases edit with
    | put key value =>
      dsimp only [single,WordHashArenaMode.singleState]
      cases hv : WordHashWordPut.value (WordHashSnapshotControl.put (WordHashSnapshotErase.program width) limit
          (encode current fixed) false (WordHashArenaMode.singleState current) scratch key value) with
      | none =>
        have hi:=single_output current fixed (WordHashWordInsert.result
          (WordHashSnapshotControl.put (WordHashSnapshotErase.program width) limit (encode current fixed) false
            (WordHashArenaMode.singleState current) scratch key value).machine)
        simp only [WordHashFlatControl.encode,hl,WordHashArenaMode.singleState] at hv hi
        simp only [hv,Refines,hi.1,hi.2,WordHashArenaMode.singleResult]
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega
      | some bank =>
        have hi:=single_output current fixed bank
        simp only [WordHashFlatControl.encode,hl,WordHashArenaMode.singleState] at hv hi
        simp only [hv,Refines,hi.1,hi.2,WordHashArenaMode.singleResult]
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega
    | erase key =>
      dsimp only [single,WordHashArenaMode.singleState]
      have hi:=single_output current fixed (WordHashSnapshotControl.erase (WordHashSnapshotErase.program width) limit
        (encode current fixed) false (WordHashArenaMode.singleState current) scratch key).1.bank
      simp only [WordHashFlatControl.encode,hl,WordHashArenaMode.singleState] at hi
      simp only [Refines,hi.1,hi.2,WordHashArenaMode.singleResult]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega
  | active oc nc oh nh os ns =>
    simp only [WordHashFlatControl.encode,hl,h1,ite_true]
    cases edit with
    | put key value =>
      have hi:=normalized_dual_output hw current fixed
        (WordHashSnapshotControl.scheduledPut (WordHashSnapshotErase.program width) limit (encode current fixed)
          (WordHashArenaMode.dualState current) scratch key value).state
      dsimp only [dual,WordHashArenaMode.dualState]
      simp only [WordHashFlatControl.encode,hl,WordHashArenaMode.dualState] at hi
      simp only [Refines,hi.1,hi.2.1,hi.2.2.1]
      have h:=hi.2.2.2
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega
    | erase key =>
      have hi:=normalized_dual_output hw current fixed
        (WordHashSnapshotControl.scheduledErase (WordHashSnapshotErase.program width) limit (encode current fixed)
          (WordHashArenaMode.dualState current) scratch key).state
      dsimp only [dual,WordHashArenaMode.dualState]
      simp only [WordHashFlatControl.encode,hl,WordHashArenaMode.dualState] at hi
      simp only [Refines,hi.1,hi.2.1,hi.2.2.1]
      have h:=hi.2.2.2
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega

end DynamicLexBFS.WordHashResidentCore
