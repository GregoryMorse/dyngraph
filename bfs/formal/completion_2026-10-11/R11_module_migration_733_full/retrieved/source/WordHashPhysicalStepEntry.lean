module
public import WordHashPhysicalCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalStepEntry
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)

def Budget {width : Nat} (capacity : Nat) (words : List (Word width)) (frame : Frame width) : Prop :=
  words.length+79+8+4*(frame.count.val+1)≤capacity ∧
    (frame.tag.val=1 → words.length+79+8+4*(frame.otherCount.val+1)≤capacity)

def protectedCore {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : State width) : WordHashPhysicalCore.Outcome width :=
  let saved:=WordHashPhysicalStack.run base (WordHashInteriorStepCost.saveCode WordHashCallerLayout.locations) physical
  let called:=WordHashPhysicalCore.execute base limit frame scratch edit saved
  {called with core:=WordHashPhysicalStack.run base (WordHashInteriorStepCost.restoreCode WordHashCallerLayout.locations) called.core}

theorem protected_core_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (hs : Budget capacity stack.words frame) :
    WordHashPhysicalCore.ResultRep base capacity (WordHashInteriorStepCost.protectedCoreRaw limit frame heap scratch edit stack)
      (protectedCore base limit frame scratch edit physical) := by
  have hp:=WordHashPhysicalStack.caller_save_refines base capacity stack physical h geo.fits (by have ht:=hs.1;omega)
  rw [←WordHashPhysicalStack.step_save_code_equal] at hp
  have hb : WordHashPhysicalCore.Budget capacity
      (WordHashInteriorUnlinkCost.run (WordHashInteriorStepCost.saveCode WordHashCallerLayout.locations) stack).words frame := by
    rw [WordHashInteriorStepCost.save_output]
    change (WordHashCallerLayout.locations.map stack.store.registers++stack.words).length+8+4*(frame.count.val+1)≤capacity ∧ _
    simp only [List.length_append,List.length_map,WordHashCallerLayout.location_count]
    constructor
    · have ht:=hs.1;omega
    · intro ha;have ht:=hs.2 ha;omega
  have hc:=WordHashPhysicalCore.execute_refines base capacity limit frame heap scratch edit _ _ hp
    (by intro a ha;rw [WordHashInteriorStepCost.save_output];exact hm a ha) geo hb
  have hr:=WordHashPhysicalStack.caller_restore_refines base capacity _ _ hc.stack geo.fits
  rw [←WordHashPhysicalStack.step_restore_code_equal] at hr
  refine ⟨hr,hc.frame,hc.accepted,?_⟩
  intro a ha
  exact (hr.heap a ha).trans (congrArg (fun memory=>memory a) (WordHashInteriorStepCost.protected_core_heap limit frame heap scratch edit stack).symm)

theorem protected_core_registers {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (hs : Budget capacity stack.words frame) :
    (protectedCore base limit frame scratch edit physical).core.store.registers=physical.store.registers := by
  have hr:=protected_core_refines base capacity limit frame heap scratch edit stack physical h hm geo hs
  exact hr.stack.registers.trans ((WordHashInteriorStepCost.protected_core_output limit frame heap scratch edit stack).1.trans h.registers.symm)

theorem protected_core_returns_sp {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (hs : Budget capacity stack.words frame) :
    (protectedCore base limit frame scratch edit physical).core.sp=physical.sp := by
  have hr:=protected_core_refines base capacity limit frame heap scratch edit stack physical h hm geo hs
  apply Fin.ext
  rw [hr.stack.height,(WordHashInteriorStepCost.protected_core_output limit frame heap scratch edit stack).2.1,h.height]

def enter {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) (physical : State width) : State width :=
  let input:=WordHashMaterializedSetup.source limit frame physical.store.heap scratch (word width 0) raw (word width 0)
  WordHashPhysicalCaller.ingress input WordHashCallerIngress.program physical

theorem enter_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a) :
    Rep base capacity (WordHashInteriorStepCost.enterRaw limit frame heap scratch raw stack) (enter limit frame scratch raw physical) := by
  let input:=WordHashMaterializedSetup.source limit frame heap scratch (word width 0) raw (word width 0)
  have hi:=WordHashPhysicalCaller.initialize_refines base capacity input stack physical h hm
  change Rep base capacity {stack with store:=WordHashCallerIngress.run input WordHashCallerIngress.program ⟨stack.store.registers,heap⟩}
    (WordHashPhysicalCaller.ingress {input with heap:=physical.store.heap} WordHashCallerIngress.program physical)
  rw [WordHashPhysicalCaller.ingress_source_heap_unused]
  exact hi

theorem enter_retains_ram {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) (physical : State width) :
    (enter limit frame scratch raw physical).store.heap=physical.store.heap := by
  unfold enter WordHashPhysicalCaller.ingress
  exact WordHashCallerIngress.heap_output _ _ _

theorem protected_core_preserves_saved_prefix {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (geo : WordHashPhysicalCore.Geometry base capacity limit frame) (hs : Budget capacity stack.words frame) :
    WordHashPhysicalStack.StackRep base stack.words (protectedCore base limit frame scratch edit physical).core.store.heap := by
  have hr:=protected_core_refines base capacity limit frame heap scratch edit stack physical h hm geo hs
  have hw:=(WordHashInteriorStepCost.protected_core_output limit frame heap scratch edit stack).2.1
  generalize he : WordHashInteriorStepCost.protectedCoreRaw limit frame heap scratch edit stack=expected at hr hw
  generalize ha : protectedCore base limit frame scratch edit physical=actual at hr
  have hp:=hr.stack.stack
  rw [hw] at hp
  exact hp

end DynamicLexBFS.WordHashPhysicalStepEntry
