module
public import WordHashMachineABI

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashABICallSetup
open WordHashLookupPacket WordHashFlatControl WordHashMachineABI

def inputCode : Code :=
  .sequence (.setContext .start (.input .start))
    (.sequence (.setContext .capacity (.input .capacity))
      (.sequence (.setContext .initialized (.input .initialized)) (.setContext .live (.input .live))))

theorem input_refinement {width : Nat} (machine : Machine width) :
    (run inputCode machine).1={machine with context:=machine.inputs} ∧ (run inputCode machine).2=11 := by
  exact ⟨rfl,rfl⟩

def stageCode (destination : Bool) : Code :=
  .sequence (.assign .fuel (.context .start))
  (.sequence (.assign .cursor (.context .capacity))
  (.sequence (.assign .nodeTag (.context .initialized))
  (.sequence (.assign .key (.frame (if destination then .newCapacity else .oldCapacity)))
  (.sequence (.assign .value (.frame (if destination then .otherHead else .head)))
  (.sequence (.assign .next (.frame (if destination then .otherCount else .count)))
  (.sequence (.assign .answerTag (.frame (if destination then .destination else .source)))
  (.sequence
    (.branch (.equal (.register .answerTag) (.literal 1))
      (.assign .answer (.add (.literal 1) (.multiply (.literal 7) (.context .live))))
      (.assign .answer (.literal 1)))
    (.branch (.equal (.register .answerTag) (.literal 1))
      (.sequence (.assign .query (.frame .secondBits)) (.assign .control (.frame .secondSalt)))
      (.sequence (.assign .query (.frame .firstBits)) (.assign .control (.frame .firstSalt)))))))))))

theorem stage_refinement {width : Nat} (machine : Machine width) (destination : Bool)
    (hw : 14<2^width) (hb : 1+7*machine.context.live.val<2^width) :
    (run (stageCode destination) machine).1=
      {machine with packet:=(WordHashControlFrames.staged machine.context.live machine.frame destination
        machine.context.start machine.context.capacity machine.context.initialized).packet} := by
  cases destination
  · by_cases hs : machine.frame.source.val=1 <;>
      simp (disch:=omega) [stageCode,run,test,evaluate,WordHashWordProgram.contextGet,
        WordHashScalarLanguage.get,WordHashScalarLanguage.put,WordHashFrameReadProgram.get,
        WordHashControlFrames.staged,WordHashControlFrames.metadata,WordHashControlFrames.slot,
        WordHashControlFrames.capacity,WordHashControlFrames.head,WordHashControlFrames.live,
        word_value,unflag,WordHashArena.base,hs]
  · by_cases hs : machine.frame.destination.val=1 <;>
      simp (disch:=omega) [stageCode,run,test,evaluate,WordHashWordProgram.contextGet,
        WordHashScalarLanguage.get,WordHashScalarLanguage.put,WordHashFrameReadProgram.get,
        WordHashControlFrames.staged,WordHashControlFrames.metadata,WordHashControlFrames.slot,
        WordHashControlFrames.capacity,WordHashControlFrames.head,WordHashControlFrames.live,
        word_value,unflag,WordHashArena.base,hs]

theorem stage_work {width : Nat} (machine : Machine width) (destination : Bool) :
    (run (stageCode destination) machine).2≤41 := by
  have h:=work_bound machine (stageCode destination)
  have he : bound (stageCode destination)=41:=by cases destination <;> rfl
  rw [he] at h
  exact h

def collectCode : Code :=
  .sequence
    (.sequence (.setContext .start (.register .answer))
      (.sequence (.setContext .capacity (.register .key))
        (.sequence (.setContext .initialized (.register .value)) (.setContext .live (.register .next)))))
    (.sequence (.setParameter .bits (.register .query)) (.setParameter .salt (.register .control)))

theorem collect_refinement {width : Nat} (machine : Machine width) :
    (run collectCode machine).1={machine with context:=WordHashControlFrames.context machine.packet, parameters:=WordHashControlFrames.params machine.packet} ∧ (run collectCode machine).2=17 := by
  exact ⟨rfl,rfl⟩

def entryCode : Code :=
  .sequence (.assign .value (.register .cursor))
  (.sequence (.assign .next (.register .nodeTag))
  (.sequence (.assign .nodeTag (.context .initialized))
  (.sequence (.assign .control (.literal 0))
  (.sequence (.assign .cursor (.literal 0))
  (.sequence (.assign .query (.literal 0))
  (.sequence (.assign .key (.literal 0))
  (.sequence (.assign .answerTag (.literal 0)) (.assign .answer (.literal 0)))))))))

theorem entry_refinement {width : Nat} (machine : Machine width) :
    (run entryCode machine).1={machine with packet:=(WordHashWordErase.entry
      ⟨machine.heap,machine.context.initialized,machine.context.live⟩ (word width 0)
      machine.packet.fuel machine.packet.cursor machine.packet.nodeTag).packet} ∧
      (run entryCode machine).2=26 := by
  simp only [entryCode,run,evaluate,WordHashWordProgram.contextGet,WordHashScalarLanguage.get,WordHashScalarLanguage.put,WordHashWordErase.entry]
  exact ⟨True.intro,True.intro⟩

def program (destination : Bool) : Code :=
  .sequence inputCode (.sequence (stageCode destination) (.sequence collectCode entryCode))

theorem program_work {width : Nat} (machine : Machine width) (destination : Bool) :
    (run (program destination) machine).2≤98 := by
  have h:=work_bound machine (program destination)
  have he : bound (program destination)=98:=by cases destination <;> rfl
  rw [he] at h
  exact h

theorem program_refinement {width : Nat} (machine : Machine width) (destination : Bool)
    (hw : 14<2^width) (hb : 1+7*machine.inputs.live.val<2^width) :
    let out:=(run (program destination) machine).1
    out.context=WordHashControlFrames.contextSpec machine.inputs.live machine.frame destination ∧
      out.parameters=WordHashControlFrames.metadata machine.frame destination ∧
      out.packet=(WordHashWordErase.entry (WordHashControlFrames.bank machine.frame destination machine.heap)
        (word width 0) machine.inputs.start machine.inputs.capacity machine.inputs.initialized).packet ∧
      out.frame=machine.frame ∧ out.heap=machine.heap ∧ out.inputs=machine.inputs := by
  have hi:=input_refinement machine
  have hs:=stage_refinement {machine with context:=machine.inputs} destination hw hb
  unfold program
  simp only [run,hi.1,hs,collect_refinement,entry_refinement]
  dsimp only [WordHashControlFrames.staged,WordHashControlFrames.context,WordHashControlFrames.params,
    WordHashControlFrames.contextSpec,WordHashControlFrames.bank]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro

-- Input ports are the caller interface. Initial context and parameter contents
-- need not be prepared: the program overwrites them before use.
def initial {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) : Machine width :=
  ⟨⟨fuel,value,next,limit⟩,⟨scratch.pc,scratch.fuel,scratch.cursor,scratch.query⟩,
    ⟨scratch.key,scratch.value⟩,scratch,frame,heap⟩

def assemble {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) : WordHashControlFrames.CallFrame width :=
  let out:=run (program destination) (initial limit frame heap scratch fuel value next)
  ⟨out.1.context,out.1.parameters,⟨out.1.packet,out.1.heap⟩,out.2⟩

theorem assemble_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (assemble limit frame destination heap scratch fuel value next).context=WordHashControlFrames.contextSpec limit frame destination ∧
      (assemble limit frame destination heap scratch fuel value next).metadata=WordHashControlFrames.metadata frame destination ∧
      (assemble limit frame destination heap scratch fuel value next).machine=
        WordHashWordErase.entry (WordHashControlFrames.bank frame destination heap) (word width 0) fuel value next ∧
      (assemble limit frame destination heap scratch fuel value next).work≤98 := by
  have h:=program_refinement (initial limit frame heap scratch fuel value next) destination hw hb
  have hc:=program_work (initial limit frame heap scratch fuel value next) destination
  dsimp only [initial] at h
  unfold assemble
  dsimp only [initial]
  exact ⟨h.1,h.2.1,by rw [h.2.2.1,h.2.2.2.2.1];rfl,hc⟩

end DynamicLexBFS.WordHashABICallSetup
