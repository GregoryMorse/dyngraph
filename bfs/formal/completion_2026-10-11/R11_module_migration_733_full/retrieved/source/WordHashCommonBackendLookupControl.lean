module
public import WordHashCommonBackendGuard

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendLookupControl
open WordHashLookupPacket (Word word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonLayout (width)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep Ready fuel)
open WordHashCommonBackendSnapshot (snapshot Snapshot)

def more {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) : Bool :=
  if (WordHashInteriorLookup.fuel physical.store).val=0 then false else
    WordHashInteriorStore.test WordHashWordLookupLoop.active physical.store

def next {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) : WordHashPhysicalStack.State dataWidth :=
  if more physical then WordHashPhysicalLoops.stepRaw base.val physical else physical

def tag (dataWidth value : Nat) (state : State dataWidth) : State dataWidth × Nat :=
  execute (WordHashCommonBackendActions.atom dataWidth (.literal .tag (word (width (layout dataWidth budget)) value))) state

theorem tag_snapshot (dataWidth value : Nat) (state : State dataWidth) : snapshot (tag dataWidth value state).1=snapshot state := rfl

theorem tag_value (dataWidth value : Nat) (state : State dataWidth) :
    (tag dataWidth value state).1.machine.core.registers .tag=word (width (layout dataWidth budget)) value := rfl

theorem tag_count (dataWidth value : Nat) (state : State dataWidth) : (tag dataWidth value state).2=1 := rfl

theorem tag_refines (dataWidth value : Nat) (state : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (tag dataWidth value state).1 physical ∧ Cache dataWidth (tag dataWidth value state).1 :=
  ⟨WordHashCommonBackendCore.snapshot_core physical h (tag_snapshot dataWidth value state),
    WordHashCommonBackendSnapshot.transport_cache cache (tag_snapshot dataWidth value state)⟩

theorem fuel_guard (dataWidth : Nat) (state : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    (WordHashCommonBackendGuard.profile dataWidth (.argument .initialized) 0 .equal state).1.2=
      decide ((WordHashInteriorLookup.fuel physical.store).val=0) := by
  have hg:=(WordHashCommonBackendGuard.profile_correct dataWidth (.argument .initialized) 0 .equal state physical h cache).2.2.1
  have hz : (word dataWidth 0).val=0 := WordHashLookupPacket.word_value _ _ (Nat.two_pow_pos _)
  change (WordHashCommonBackendGuard.profile dataWidth (.argument .initialized) 0 .equal state).1.2=
    decide ((physical.store.registers (.argument .initialized)).val=0)
  simpa only [WordHashCommonBackendGuard.reference,hz] using hg

theorem active_guard (dataWidth : Nat) (state : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    (WordHashCommonBackendGuard.profile dataWidth (.packet false .control) 6 .less state).1.2=
      WordHashInteriorStore.test WordHashWordLookupLoop.active physical.store :=
  (WordHashCommonBackendGuard.profile_correct dataWidth (.packet false .control) 6 .less state physical h cache).2.2.1

def advance (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) : State dataWidth × Nat :=
  let checked:=WordHashCommonBackendGuard.profile dataWidth (.argument .initialized) 0 .equal state
  if checked.1.2 then
    let done:=tag dataWidth 0 checked.1.1
    (done.1,checked.2+done.2)
  else
    let active:=WordHashCommonBackendGuard.profile dataWidth (.packet false .control) 6 .less checked.1.1
    if active.1.2 then
      let moved:=WordHashCommonBackendLookupStep.profile dataWidth base active.1.1
      let again:=tag dataWidth 1 moved.1
      (again.1,checked.2+active.2+moved.2+again.2)
    else
      let done:=tag dataWidth 0 active.1.1
      (done.1,checked.2+active.2+done.2)

theorem advance_refines (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (advance dataWidth base state).1 (next base physical) ∧
    Cache dataWidth (advance dataWidth base state).1 ∧
    (advance dataWidth base state).1.machine.core.registers .tag=
      word (width (layout dataWidth budget)) (if more physical then 1 else 0) ∧
    (advance dataWidth base state).2≤WordHashCommonROMNativeCall.allowance+77 := by
  let checked:=WordHashCommonBackendGuard.profile dataWidth (.argument .initialized) 0 .equal state
  have hf:=WordHashCommonBackendGuard.profile_correct dataWidth (.argument .initialized) 0 .equal state physical h cache
  have ht:=fuel_guard dataWidth state physical h cache
  by_cases hz : (WordHashInteriorLookup.fuel physical.store).val=0
  · have test : checked.1.2=true := by rw [ht];simp only [hz,decide_true]
    have hd:=tag_refines dataWidth 0 checked.1.1 physical hf.1 hf.2.1
    dsimp only [checked] at test
    simp only [advance,test,ite_true]
    refine ⟨?_,hd.2,?_,?_⟩
    · simpa only [next,more,hz,ite_true,Bool.false_eq_true,ite_false] using hd.1
    · simpa only [more,hz,ite_true,Bool.false_eq_true,ite_false] using tag_value dataWidth 0 checked.1.1
    · have cost:=hf.2.2.2;rw [tag_count];omega
  · have test : checked.1.2=false := by rw [ht];simp only [hz,decide_false]
    let active:=WordHashCommonBackendGuard.profile dataWidth (.packet false .control) 6 .less checked.1.1
    have ha:=WordHashCommonBackendGuard.profile_correct dataWidth (.packet false .control) 6 .less checked.1.1 physical hf.1 hf.2.1
    have hat:=active_guard dataWidth checked.1.1 physical hf.1 hf.2.1
    by_cases running : WordHashInteriorStore.test WordHashWordLookupLoop.active physical.store=true
    · have selected : active.1.2=true := hat.trans running
      dsimp only [active,checked] at selected
      dsimp only [checked] at test
      have moved:=WordHashCommonBackendLookupStep.profile_refines dataWidth base active.1.1 physical ha.1 ha.2.1
      have hd:=tag_refines dataWidth 1 (WordHashCommonBackendLookupStep.profile dataWidth base active.1.1).1 _ moved.1 moved.2.1
      simp only [advance,test,Bool.false_eq_true,ite_false,selected,ite_true]
      refine ⟨?_,hd.2,?_,?_⟩
      · simpa only [next,more,hz,ite_false,running,ite_true] using hd.1
      · simpa only [more,hz,ite_false,running,ite_true] using tag_value dataWidth 1 (WordHashCommonBackendLookupStep.profile dataWidth base active.1.1).1
      · have costF:=hf.2.2.2;have costA:=ha.2.2.2;have costM:=moved.2.2;rw [tag_count]
        dsimp only [active,checked] at costA costM
        omega
    · have stopped : WordHashInteriorStore.test WordHashWordLookupLoop.active physical.store=false := Bool.eq_false_iff.mpr running
      have selected : active.1.2=false := hat.trans stopped
      dsimp only [active,checked] at selected
      dsimp only [checked] at test
      have hd:=tag_refines dataWidth 0 active.1.1 physical ha.1 ha.2.1
      simp only [advance,test,Bool.false_eq_true,ite_false,selected]
      refine ⟨?_,hd.2,?_,?_⟩
      · simpa only [next,more,hz,ite_false,stopped,Bool.false_eq_true] using hd.1
      · simpa only [more,hz,ite_false,stopped,Bool.false_eq_true] using tag_value dataWidth 0 active.1.1
      · have costF:=hf.2.2.2;have costA:=ha.2.2.2;rw [tag_count]
        dsimp only [active,checked] at costA
        omega

theorem advance_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) (h : Ready dataWidth state) :
    Ready dataWidth (advance dataWidth base state).1 := by
  obtain ⟨cache,physical,hr⟩:=h
  have hs:=advance_refines dataWidth base state physical hr cache
  exact WordHashCommonBackendCore.ready_of_core dataWidth _ _ hs.1 hs.2.1

theorem more_nonzero {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) (h : more physical=true) :
    (WordHashInteriorLookup.fuel physical.store).val≠0 := by
  intro zero
  simp only [more,zero,ite_true,Bool.false_eq_true] at h

def testTag (dataWidth : Nat) (state : State dataWidth) : (State dataWidth × Bool) × Nat :=
  let checked:=execute (WordHashCommonBackendActions.atom dataWidth (.literal .next (word (width (layout dataWidth budget)) 0))) state
  ((checked.1,WordHashCommonPrimitive.compare .equal (checked.1.machine.core.registers .tag) (checked.1.machine.core.registers .next)),checked.2+1)

theorem test_snapshot (dataWidth : Nat) (state : State dataWidth) : snapshot (testTag dataWidth state).1.1=snapshot state := rfl

theorem test_count (dataWidth : Nat) (state : State dataWidth) : (testTag dataWidth state).2=2 := rfl

theorem test_flag (dataWidth : Nat) (state : State dataWidth) :
    (testTag dataWidth state).1.2=decide ((state.machine.core.registers .tag).val=0) := by
  change decide ((state.machine.core.registers .tag).val=(word (width (layout dataWidth budget)) 0).val)=_
  rw [WordHashCommonCode.small_value (layout dataWidth budget) 0 (by decide)]

theorem flag_zero (cfg : WordHashCommonLayout.Layout) (flag : Bool) :
    decide ((word (width cfg) (if flag then 1 else 0)).val=0)= !flag := by
  have h0:=WordHashCommonCode.small_value cfg 0 (by decide)
  have h1:=WordHashCommonCode.small_value cfg 1 (by decide)
  cases flag <;> simp only [Bool.false_eq_true,ite_true,ite_false,h0,h1] <;> decide

abbrev Live (dataWidth : Nat) := {state : State dataWidth // Ready dataWidth state}

def round (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : (Live dataWidth × Bool) × Nat :=
  let moved:=advance dataWidth base state.val
  let checked:=testTag dataWidth moved.1
  let valid:=WordHashCommonBackendCore.snapshot_ready (advance_ready dataWidth base state.val state.property) (test_snapshot dataWidth moved.1)
  ((⟨checked.1.1,valid⟩,checked.1.2),moved.2+checked.2)

theorem round_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val physical) :
    CoreRep dataWidth (round dataWidth base state).1.1.val (next base physical) ∧
    (round dataWidth base state).1.2= !more physical ∧
    (round dataWidth base state).2≤WordHashCommonROMNativeCall.allowance+79 := by
  have ha:=advance_refines dataWidth base state.val physical h state.property.1
  refine ⟨?_,?_,?_⟩
  · exact WordHashCommonBackendCore.snapshot_core _ ha.1 (test_snapshot dataWidth _)
  · change (testTag dataWidth (advance dataWidth base state.val).1).1.2=_
    rw [test_flag,ha.2.2.1]
    exact flag_zero (layout dataWidth budget) (more physical)
  · have hc:=test_count dataWidth (advance dataWidth base state.val).1
    change (advance dataWidth base state.val).2+(testTag dataWidth (advance dataWidth base state.val).1).2≤_
    omega

theorem round_fuel (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val physical) :
    fuel dataWidth (round dataWidth base state).1.1.val=
      if more physical then fuel dataWidth state.val-1 else fuel dataWidth state.val := by
  have hr:=(round_refines dataWidth base state physical h).1
  have before:=WordHashCommonBackendCore.fuel_matches dataWidth state.val physical h
  have after:=WordHashCommonBackendCore.fuel_matches dataWidth (round dataWidth base state).1.1.val _ hr
  cases hm : more physical with
  | false =>
    simp only [next,hm,Bool.false_eq_true,ite_false] at after ⊢
    exact after.trans before.symm
  | true =>
    simp only [next,hm,ite_true] at after ⊢
    have hv : (word dataWidth ((WordHashInteriorLookup.fuel physical.store).val-1)).val=(WordHashInteriorLookup.fuel physical.store).val-1 :=
      WordHashLookupPacket.word_value _ _ (by have hf:=(WordHashInteriorLookup.fuel physical.store).isLt;omega)
    rw [WordHashPhysicalLoops.step_fuel,hv] at after
    exact after.trans (congrArg (fun n=>n-1) before.symm)

theorem round_continues (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val physical)
    (continuing : ¬(round dataWidth base state).1.2=true) : more physical=true := by
  have flag:=(round_refines dataWidth base state physical h).2.1
  cases hm : more physical with
  | true => rfl
  | false =>
    have ht : (round dataWidth base state).1.2=true := flag.trans (by rw [hm];rfl)
    exact False.elim (continuing ht)

theorem round_decreases (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (continuing : ¬(round dataWidth base state).1.2=true) :
    fuel dataWidth (round dataWidth base state).1.1.val<fuel dataWidth state.val := by
  obtain ⟨_,physical,h⟩:=state.property
  have hm:=round_continues dataWidth base state physical h continuing
  have hz:=more_nonzero physical hm
  have before:=WordHashCommonBackendCore.fuel_matches dataWidth state.val physical h
  have after:=round_fuel dataWidth base state physical h
  simp only [hm,ite_true] at after
  rw [before] at after ⊢
  omega

theorem physical_lookup_eq (dataWidth : Nat) (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalLoops.lookup base.val physical=
      if more physical then WordHashPhysicalLoops.lookup base.val (WordHashPhysicalLoops.stepRaw base.val physical) else physical := by
  rw [WordHashPhysicalLoops.lookup]
  by_cases hz : (WordHashInteriorLookup.fuel physical.store).val=0
  · simp only [hz,dite_true,more,ite_true,Bool.false_eq_true,ite_false]
  · simp only [hz,dite_false,more,ite_false]

end DynamicLexBFS.WordHashCommonBackendLookupControl

