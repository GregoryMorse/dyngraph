module
public import WordHashPhysicalFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalCore
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)

structure Geometry {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) : Prop where
  fits : base+capacity<2^width
  pastBanks : 1+14*limit.val≤base
  literals : 14<2^width
  oldCapacity : frame.oldCapacity.val≤limit.val
  newCapacity : frame.newCapacity.val≤limit.val

theorem layout {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (geo : Geometry base capacity limit frame) : WordHashPhysicalBank.Layout base capacity limit frame destination := by
  refine ⟨geo.fits,geo.pastBanks,?_,geo.literals⟩
  cases destination
  · exact geo.oldCapacity
  · exact geo.newCapacity

theorem normalized_geometry {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (geo : Geometry base capacity limit frame) : Geometry base capacity limit (WordHashFlatNormalize.normalize frame) := by
  have hc:=WordHashPhysicalFrame.normalized_caps limit frame geo.oldCapacity geo.newCapacity
  exact ⟨geo.fits,geo.pastBanks,geo.literals,hc.1,hc.2⟩

def Budget {width : Nat} (capacity : Nat) (words : List (Word width)) (frame : Frame width) : Prop :=
  words.length+8+4*(frame.count.val+1)≤capacity ∧
    (frame.tag.val=1 → words.length+8+4*(frame.otherCount.val+1)≤capacity)

theorem normalized_budget {width : Nat} (capacity : Nat) (words : List (Word width)) (frame : Frame width)
    (hs : Budget capacity words frame) : Budget capacity words (WordHashFlatNormalize.normalize frame) := by
  unfold WordHashFlatNormalize.normalize
  split
  · rename_i ht
    refine ⟨hs.2 ht.1,?_⟩
    intro impossible
    change (word width 0).val=1 at impossible
    rw [word_value width 0 (Nat.two_pow_pos width)] at impossible
    contradiction
  · exact hs

def control {width : Nat} (frame : Frame width) (physical : State width) : WordHashPhysicalControl.State width :=
  ⟨physical,frame.head,frame.count,frame.otherHead,frame.otherCount⟩

theorem control_refines {width : Nat} (base capacity : Nat) (frame : Frame width) (heap : Word width → Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a) :
    WordHashPhysicalControl.Rep base capacity stack (WordHashABIResidentCore.dual frame heap) (control frame physical) := by
  refine ⟨h,rfl,rfl,rfl,rfl,?_⟩
  intro a ha;exact (h.heap a ha).trans (hm a ha)

def migrating {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : State width) : WordHashPhysicalControl.Outcome width :=
  match edit with
  | .put key value => WordHashPhysicalSchedule.put base limit frame scratch key value (control frame physical)
  | .erase key => WordHashPhysicalSchedule.erase base limit frame scratch key (control frame physical)

theorem migrating_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : Geometry base capacity limit frame) (hs : Budget capacity stack.words frame) (active : frame.tag.val=1) :
    let expected:=WordHashInteriorCoreCost.migratingRaw limit frame heap scratch edit stack
    let actual:=migrating base limit frame scratch edit physical
    WordHashPhysicalControl.Rep base capacity expected.1 expected.2.state actual.state ∧ actual.accepted=expected.2.accepted := by
  have hr:=control_refines base capacity frame heap stack physical h hm
  cases edit with
  | put key value => exact WordHashPhysicalSchedule.put_refines base capacity limit frame _ scratch key value stack _ hr (layout _ _ _ _ false geo) (layout _ _ _ _ true geo) hs.1
  | erase key => exact WordHashPhysicalSchedule.erase_refines base capacity limit frame _ scratch key stack _ hr (layout _ _ _ _ false geo) (layout _ _ _ _ true geo) hs.1 (hs.2 active)

structure Outcome (width : Nat) where
  core : State width
  frame : Frame width
  accepted : Bool

structure ResultRep {width : Nat} (base capacity : Nat)
    (expected : StackState width × WordHashErasedResidentCore.Outcome width) (actual : Outcome width) : Prop where
  stack : Rep base capacity expected.1 actual.core
  frame : actual.frame=expected.2.frame
  accepted : actual.accepted=expected.2.accepted
  heap : ∀ a,WordHashPhysicalStack.outside base capacity a → actual.core.store.heap a=expected.2.heap a

def finishDual {width : Nat} (frame : Frame width) (changed : WordHashPhysicalControl.Outcome width) : Outcome width :=
  let installed:=WordHashPhysicalFrame.dual frame changed.state.oldHead changed.state.oldCount changed.state.newHead changed.state.newCount changed.state.core
  let retired:=WordHashPhysicalFrame.normalize installed.frame installed.core
  ⟨retired.core,retired.frame,changed.accepted⟩

def finishDualRaw {width : Nat} (frame : Frame width) (changed : StackState width × WordHashInteriorControl.Outcome width) :=
  let installed:=WordHashInteriorFrame.dualRaw frame changed.2.state changed.1
  let retired:=WordHashInteriorFrame.normalizeRaw installed.2 installed.1
  (retired.1,(⟨retired.2,changed.2.state.memory,changed.2.accepted⟩ : WordHashErasedResidentCore.Outcome width))

theorem finish_dual_refines {width : Nat} (base capacity : Nat) (frame : Frame width)
    (changed : StackState width × WordHashInteriorControl.Outcome width) (actual : WordHashPhysicalControl.Outcome width)
    (h : WordHashPhysicalControl.Rep base capacity changed.1 changed.2.state actual.state)
    (ha : actual.accepted=changed.2.accepted) : ResultRep base capacity (finishDualRaw frame changed) (finishDual frame actual) := by
  have hi:=WordHashPhysicalFrame.dual_refines base capacity frame changed.2.state changed.1 actual.state.core h.stack
  have hn:=WordHashPhysicalFrame.normalize_refines base capacity (WordHashInteriorFrame.dualRaw frame changed.2.state changed.1).2 _ _ hi.1
  unfold finishDual finishDualRaw
  dsimp only
  rw [h.oldHead,h.oldCount,h.newHead,h.newCount,hi.2]
  refine ⟨hn.1,hn.2,ha,?_⟩
  intro a hout
  rw [WordHashPhysicalFrame.normalize_heap]
  unfold WordHashPhysicalFrame.dual
  rw [WordHashPhysicalFrame.raw_heap]
  exact h.memory a hout

def finishPut {width : Nat} (frame : Frame width) (placed : State width) : Outcome width :=
  let installed:=WordHashPhysicalFrame.single frame (WordHashPhysicalErase.headCount placed) (WordHashPhysicalErase.liveCount placed) placed
  ⟨installed.core,installed.frame,if (WordHashPhysicalControl.returnedPacket placed).answerTag.val=0 then false else true⟩

def finishPutRaw {width : Nat} (frame : Frame width) (placed : StackState width) :=
  match WordHashInteriorControl.value (WordHashInteriorControlCost.observation placed) with
  | none =>
    let bank:=WordHashWordInsert.result (WordHashInteriorControlCost.observation placed).1
    let installed:=WordHashInteriorFrame.singleRaw frame bank placed
    (installed.1,(⟨installed.2,bank.memory,false⟩ : WordHashErasedResidentCore.Outcome width))
  | some bank =>
    let installed:=WordHashInteriorFrame.singleRaw frame bank placed
    (installed.1,(⟨installed.2,bank.memory,true⟩ : WordHashErasedResidentCore.Outcome width))

theorem finish_put_refines {width : Nat} (base capacity : Nat) (frame : Frame width) (placed : StackState width) (actual : State width)
    (h : Rep base capacity placed actual) : ResultRep base capacity (finishPutRaw frame placed) (finishPut frame actual) := by
  let bank:=WordHashWordInsert.result (WordHashInteriorControlCost.observation placed).1
  have hc:=WordHashPhysicalErase.result_counters base capacity placed actual h
  have hp:=WordHashPhysicalControl.returned_packet base capacity placed actual h
  have hi:=WordHashPhysicalFrame.single_refines base capacity frame bank placed actual h
  unfold finishPut finishPutRaw WordHashInteriorControl.value
  dsimp only
  rw [hc.1,hc.2,hp]
  by_cases hz : (WordHashInteriorControlCost.observation placed).1.packet.answerTag.val=0
  · simp only [hz,ite_true]
    refine ⟨hi.1,hi.2,rfl,?_⟩
    intro a hout
    change (WordHashPhysicalFrame.single frame bank.headCount bank.liveCount actual).core.store.heap a=placed.store.heap a
    unfold WordHashPhysicalFrame.single
    rw [WordHashPhysicalFrame.raw_heap];exact h.heap a hout
  · simp only [hz,ite_false]
    refine ⟨hi.1,hi.2,rfl,?_⟩
    intro a hout
    change (WordHashPhysicalFrame.single frame bank.headCount bank.liveCount actual).core.store.heap a=placed.store.heap a
    unfold WordHashPhysicalFrame.single
    rw [WordHashPhysicalFrame.raw_heap];exact h.heap a hout

def finishErase {width : Nat} (frame : Frame width) (removed : WordHashPhysicalErase.Outcome width) : Outcome width :=
  let installed:=WordHashPhysicalFrame.single frame removed.heads removed.lives removed.state
  ⟨installed.core,installed.frame,true⟩

def finishEraseRaw {width : Nat} (frame : Frame width) (removed : StackState width × WordHashHeapPut.State width) :=
  let installed:=WordHashInteriorFrame.singleRaw frame removed.2 removed.1
  (installed.1,(⟨installed.2,removed.2.memory,true⟩ : WordHashErasedResidentCore.Outcome width))

theorem finish_erase_refines {width : Nat} (base capacity : Nat) (frame : Frame width)
    (removed : StackState width × WordHashHeapPut.State width) (actual : WordHashPhysicalErase.Outcome width)
    (h : Rep base capacity removed.1 actual.state) (hh : actual.heads=removed.2.headCount) (hl : actual.lives=removed.2.liveCount)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → actual.state.store.heap a=removed.2.memory a) :
    ResultRep base capacity (finishEraseRaw frame removed) (finishErase frame actual) := by
  have hi:=WordHashPhysicalFrame.single_refines base capacity frame removed.2 removed.1 actual.state h
  unfold finishErase finishEraseRaw
  dsimp only
  rw [hh,hl]
  refine ⟨hi.1,hi.2,rfl,?_⟩
  intro a hout
  change (WordHashPhysicalFrame.single frame removed.2.headCount removed.2.liveCount actual.state).core.store.heap a=removed.2.memory a
  unfold WordHashPhysicalFrame.single
  rw [WordHashPhysicalFrame.raw_heap];exact hm a hout

def body {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : State width) : Outcome width :=
  if frame.tag.val=1 then finishDual frame (migrating base limit frame scratch edit physical) else
    match edit with
    | .put key value => finishPut frame (WordHashPhysicalControl.put base limit frame false frame.head frame.count scratch key value physical)
    | .erase key => finishErase frame (WordHashPhysicalControl.erase base limit frame false frame.head frame.count scratch key physical)

def bodyRaw {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (stack : StackState width) :=
  if frame.tag.val=1 then finishDualRaw frame (WordHashInteriorCoreCost.migratingRaw limit frame heap scratch edit stack) else
    match edit with
    | .put key value => finishPutRaw frame (WordHashInteriorControlCost.putRaw limit frame false (WordHashABIResidentCore.single frame heap) scratch key value stack)
    | .erase key => finishEraseRaw frame (WordHashInteriorControlCost.eraseRaw limit frame false (WordHashABIResidentCore.single frame heap) scratch key stack)

theorem body_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : Geometry base capacity limit frame) (hs : Budget capacity stack.words frame) :
    ResultRep base capacity (bodyRaw limit frame heap scratch edit stack) (body base limit frame scratch edit physical) := by
  unfold body bodyRaw
  split
  · have hc:=migrating_refines base capacity limit frame heap scratch edit stack physical h hm geo hs (by assumption)
    exact finish_dual_refines base capacity frame _ _ hc.1 hc.2
  · cases edit with
    | put key value =>
      have hp:=WordHashPhysicalControl.put_refines base capacity limit frame false (WordHashABIResidentCore.single frame heap) scratch key value stack physical h hm (layout _ _ _ _ false geo)
      exact finish_put_refines base capacity frame _ _ hp
    | erase key =>
      have he:=WordHashPhysicalControl.erase_refines base capacity limit frame false (WordHashABIResidentCore.single frame heap) scratch key stack physical h hm
        (layout _ _ _ _ false geo) (WordHashPhysicalControl.word_budget base capacity stack.words frame.count geo.fits hs.1)
      exact finish_erase_refines base capacity frame _ _ he.1 he.2.1 he.2.2.1 he.2.2.2

def execute {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : State width) : Outcome width :=
  let normalized:=WordHashPhysicalFrame.normalize frame physical
  body base limit normalized.frame scratch edit normalized.core

theorem execute_factor {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) :
    WordHashInteriorCoreCost.executeRaw limit frame heap scratch edit stack=
      bodyRaw limit (WordHashInteriorFrame.normalizeRaw frame stack).2 heap scratch edit (WordHashInteriorFrame.normalizeRaw frame stack).1 := by
  cases edit <;> rfl

theorem execute_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : Geometry base capacity limit frame) (hs : Budget capacity stack.words frame) :
    ResultRep base capacity (WordHashInteriorCoreCost.executeRaw limit frame heap scratch edit stack)
      (execute base limit frame scratch edit physical) := by
  have hn:=WordHashPhysicalFrame.normalize_refines base capacity frame stack physical h
  have hw : 0<width := by have hh:=geo.literals;cases width <;> simp_all
  have hf : (WordHashInteriorFrame.normalizeRaw frame stack).2=WordHashFlatNormalize.normalize frame :=
    hn.2.symm.trans (WordHashPhysicalFrame.normalize_frame frame physical hw)
  have gr : Geometry base capacity limit (WordHashInteriorFrame.normalizeRaw frame stack).2 := by rw [hf];exact normalized_geometry base capacity limit frame geo
  have bs : Budget capacity (WordHashInteriorFrame.normalizeRaw frame stack).1.words (WordHashInteriorFrame.normalizeRaw frame stack).2 := by
    rw [WordHashInteriorFrame.normalize_words,hf];exact normalized_budget capacity stack.words frame hs
  have hi:=body_refines base capacity limit _ heap scratch edit _ _ hn.1
    (by intro a ha;rw [WordHashInteriorFrame.normalize_heap];exact hm a ha) gr bs
  rw [execute_factor]
  unfold execute
  dsimp only
  rw [hn.2]
  exact hi

theorem execute_returns_sp {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : Geometry base capacity limit frame) (hs : Budget capacity stack.words frame) :
    (execute base limit frame scratch edit physical).core.sp=physical.sp := by
  have hr:=execute_refines base capacity limit frame heap scratch edit stack physical h hm geo hs
  apply Fin.ext
  rw [hr.stack.height,WordHashInteriorCoreCost.execute_words,h.height]

end DynamicLexBFS.WordHashPhysicalCore
