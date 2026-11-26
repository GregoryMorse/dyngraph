module
public import WordHashCommonGeneratedInstall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonGeneratedCall
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width controlAddress)
open WordHashCommonMetadataMachine (State Program run execute)

def control (layout : Layout) (field : Nat) (value : Word layout.addressWidth) : Program layout :=
  WordHashCommonGeneratedInstall.emit layout layout.length (79+layout.slots+1+field) (.scalar value.val)

theorem control_address (layout : Layout) (field : Nat) :
    WordHashCommonLayout.codeAddress layout layout.length (79+layout.slots+1+field)=controlAddress layout field := by
  apply congrArg (word (width layout))
  dsimp only [WordHashCommonLayout.codeAddress,controlAddress,WordHashCommonLayout.controlBase,
    WordHashCommonLayout.scratchBase,WordHashCommonLayout.registerBase]
  omega

theorem control_correct (layout : Layout) (field : Nat) (value : Word layout.addressWidth) (state : State layout)
    (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    (run (control layout field value) state).core.memory=
      WordHashCommonRAM.write state.core.memory (controlAddress layout field) (WordHashCommonRAM.control layout value) ∧
    (run (control layout field value) state).base=state.base ∧
    (run (control layout field value) state).mask=state.mask := by
  have h:=WordHashCommonGeneratedInstall.emit_correct layout layout.length (79+layout.slots+1+field) (.scalar value.val) state base mask
  rw [control_address] at h
  simpa only [control,WordHashCommonFieldGenerator.meaning,WordHashCommonRAM.control,WordHashCommonWord.embed_word] using h

theorem control_cost (layout : Layout) (field : Nat) (value : Word layout.addressWidth) (state : State layout) :
    (execute (control layout field value) state).2.length≤7 :=
  WordHashCommonGeneratedInstall.emit_cost layout layout.length _ _ state

def controls (layout : Layout) (stop : Word layout.addressWidth) : Program layout :=
  .sequence (control layout 0 (word layout.addressWidth 0))
    (.sequence (control layout 1 stop) (control layout 2 stop))

theorem controls_correct (layout : Layout) (stop : Word layout.addressWidth) (state : State layout)
    (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    (run (controls layout stop) state).core.memory=
      WordHashCommonRAM.write (WordHashCommonRAM.write (WordHashCommonRAM.write state.core.memory (controlAddress layout 0)
        (WordHashCommonRAM.control layout (word layout.addressWidth 0))) (controlAddress layout 1)
        (WordHashCommonRAM.control layout stop)) (controlAddress layout 2) (WordHashCommonRAM.control layout stop) ∧
    (run (controls layout stop) state).base=state.base ∧
    (run (controls layout stop) state).mask=state.mask := by
  have h0:=control_correct layout 0 (word layout.addressWidth 0) state base mask
  have h1:=control_correct layout 1 stop (run (control layout 0 (word layout.addressWidth 0)) state)
    (h0.2.1.trans base) (h0.2.2.trans mask)
  have h2:=control_correct layout 2 stop (run (control layout 1 stop) (run (control layout 0 (word layout.addressWidth 0)) state))
    (h1.2.1.trans (h0.2.1.trans base)) (h1.2.2.trans (h0.2.2.trans mask))
  dsimp only [controls,run]
  exact ⟨by rw [h2.1,h1.1,h0.1],h2.2.1.trans (h1.2.1.trans h0.2.1),h2.2.2.trans (h1.2.2.trans h0.2.2)⟩

theorem controls_cost (layout : Layout) (stop : Word layout.addressWidth) (state : State layout) :
    (execute (controls layout stop) state).2.length≤21 := by
  have h0:=control_cost layout 0 (word layout.addressWidth 0) state
  have h1:=control_cost layout 1 stop (execute (control layout 0 (word layout.addressWidth 0)) state).1
  have h2:=control_cost layout 2 stop
    (execute (control layout 1 stop) (execute (control layout 0 (word layout.addressWidth 0)) state).1).1
  simp only [controls,execute,List.length_append]
  omega

def ready (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) : Program layout :=
  let stop:=word layout.addressWidth (WordHashCodeCompile.size program)
  .sequence (WordHashCommonGeneratedInstall.image layout 0 (WordHashWideCompile.compile 0 stop program)) (controls layout stop)

theorem ready_correct (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (state : State layout)
    (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    (execute (ready layout program) state).1.core.memory=WordHashCommonInvoke.ready layout program state.core.memory ∧
    (execute (ready layout program) state).1.base=state.base ∧
    (execute (ready layout program) state).1.mask=state.mask := by
  let stop:=word layout.addressWidth (WordHashCodeCompile.size program)
  let image:=WordHashCommonGeneratedInstall.image layout 0 (WordHashWideCompile.compile 0 stop program)
  have hi:=WordHashCommonGeneratedInstall.image_correct layout 0 (WordHashWideCompile.compile 0 stop program) state base mask
  have hc:=controls_correct layout stop (run image state) (hi.2.1.trans base) (hi.2.2.trans mask)
  simp only [WordHashCommonMetadataMachine.execute_erasure]
  dsimp only [ready,run]
  exact ⟨by rw [hc.1,hi.1];rfl,hc.2.1.trans hi.2.1,hc.2.2.trans hi.2.2⟩

theorem ready_cost (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (state : State layout) :
    (execute (ready layout program) state).2.length≤42*WordHashCodeCompile.size program+21 := by
  let stop:=word layout.addressWidth (WordHashCodeCompile.size program)
  let image:=WordHashCommonGeneratedInstall.image layout 0 (WordHashWideCompile.compile 0 stop program)
  have hi:=WordHashCommonGeneratedInstall.image_cost layout 0 (WordHashWideCompile.compile 0 stop program) state
  have hc:=controls_cost layout stop (execute image state).1
  rw [WordHashWideCompile.compile_length] at hi
  change (execute image state).2.length≤42*WordHashCodeCompile.size program at hi
  change ((execute image state).2++(execute (controls layout stop) (execute image state).1).2).length≤_
  rw [List.length_append]
  omega

-- The real generated installer feeds the existing stored-word interpreter.
-- Compiled cells and construction of the loader program remain inputs.
def warm (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (state : State layout) : State layout × Nat :=
  let installed:=execute (ready layout program) state
  let called:=WordHashCommonPrimitiveLoop.profile layout installed.1.core
  ({installed.1 with core:=called.1},installed.2.length+called.2)

theorem machine_rebuild (layout : Layout) (state : WordHashCommonPrimitive.Machine layout)
    (memory : WordHashCommonRAM.Memory layout) (same : state.memory=memory) :
    (⟨memory,state.registers⟩ : WordHashCommonPrimitive.Machine layout)=state := by
  rw [←same]

theorem warm_memory (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (state : State layout) :
    (warm layout program state).1.core.memory=
      (WordHashCommonPrimitiveLoop.profile layout (execute (ready layout program) state).1.core).1.memory := rfl

theorem warm_cache (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (state : State layout) :
    (warm layout program state).1.base=(execute (ready layout program) state).1.base ∧
    (warm layout program state).1.mask=(execute (ready layout program) state).1.mask := ⟨rfl,rfl⟩

theorem warm_charge (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (state : State layout) :
    (warm layout program state).2=(execute (ready layout program) state).2.length+
      (WordHashCommonPrimitiveLoop.profile layout (execute (ready layout program) state).1.core).2 := rfl

theorem warm_correct_cost (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth)
    (state : State layout) (logical : WordHashCommonRAM.Typed layout)
    (h : WordHashCommonRAM.Rep layout state.core.memory logical)
    (room : WordHashCodeCompile.size program≤layout.length) (fits : WordHashCodeCompile.size program<2^layout.addressWidth)
    (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    WordHashCommonFrontends.project layout (warm layout program state).1.core.memory=(WordHashCompiledBody.run program logical.core).store ∧
    (warm layout program state).1.base=state.base ∧ (warm layout program state).1.mask=state.mask ∧
    (warm layout program state).2≤42*WordHashCodeCompile.size program+87*(WordHashCompiledBody.selected program logical.core).2+29 := by
  let installed:=(execute (ready layout program) state).1
  have hi:=ready_correct layout program state base mask
  have hl:=ready_cost layout program state
  have machine:=machine_rebuild layout installed.core _ hi.1
  have executed:=congrArg (WordHashCommonPrimitiveLoop.profile layout) machine
  have called:=WordHashCommonPrimitiveCall.run_stage_correct_cost layout program state.core.memory logical h installed.core.registers room fits
  dsimp only [WordHashCommonPrimitiveCall.runStage] at called
  rw [executed] at called
  constructor
  · rw [warm_memory]
    exact called.1
  refine ⟨(warm_cache layout program state).1.trans hi.2.1,(warm_cache layout program state).2.trans hi.2.2,?_⟩
  rw [warm_charge]
  change (execute (ready layout program) state).2.length+(WordHashCommonPrimitiveLoop.profile layout installed.core).2≤_
  have hc:=called.2
  change (WordHashCommonPrimitiveLoop.profile layout installed.core).2≤87*(WordHashCompiledBody.selected program logical.core).2+8 at hc
  omega

def cold (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (state : State layout) : State layout × Nat :=
  let initialized:=WordHashCommonMetadataMachine.start layout state
  let called:=warm layout program initialized.1
  (called.1,initialized.2+called.2)

theorem cold_correct_cost (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth)
    (state : State layout) (logical : WordHashCommonRAM.Typed layout)
    (h : WordHashCommonRAM.Rep layout state.core.memory logical)
    (room : WordHashCodeCompile.size program≤layout.length) (fits : WordHashCodeCompile.size program<2^layout.addressWidth) :
    WordHashCommonFrontends.project layout (cold layout program state).1.core.memory=(WordHashCompiledBody.run program logical.core).store ∧
    (cold layout program state).1.base=word (width layout) (2^layout.dataWidth) ∧
    (cold layout program state).1.mask=word (width layout) (2^layout.dataWidth-1) ∧
    (cold layout program state).2≤6*layout.dataWidth+42*WordHashCodeCompile.size program+87*(WordHashCompiledBody.selected program logical.core).2+37 := by
  have hi:=WordHashCommonMetadataMachine.initialized layout state
  have hr : WordHashCommonRAM.Rep layout (WordHashCommonMetadataMachine.start layout state).1.core.memory logical := by rw [hi.1];exact h
  have hc:=warm_correct_cost layout program (WordHashCommonMetadataMachine.start layout state).1 logical hr room fits hi.2.1 hi.2.2.1
  refine ⟨hc.1,hc.2.1.trans hi.2.1,hc.2.2.1.trans hi.2.2.1,?_⟩
  change (WordHashCommonMetadataMachine.start layout state).2+
    (warm layout program (WordHashCommonMetadataMachine.start layout state).1).2≤_
  rw [hi.2.2.2]
  have hb:=hc.2.2.2
  omega

theorem warm_rep (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth)
    (state : State layout) (logical : WordHashCommonRAM.Typed layout)
    (h : WordHashCommonRAM.Rep layout state.core.memory logical)
    (room : WordHashCodeCompile.size program≤layout.length) (fits : WordHashCodeCompile.size program<2^layout.addressWidth)
    (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    WordHashCommonRAM.Rep layout (warm layout program state).1.core.memory
      ⟨WordHashCompiledBody.run program logical.core,word layout.addressWidth (WordHashCodeCompile.size program)⟩ := by
  have hi:=ready_correct layout program state base mask
  change WordHashCommonRAM.Rep layout (WordHashCommonPrimitiveLoop.profile layout (execute (ready layout program) state).1.core).1.memory _
  rw [WordHashCommonPrimitiveLoop.profile_erasure,hi.1]
  exact WordHashCommonInvoke.invoke_correct layout program state.core.memory logical h room fits

def allowance : Nat := 42*WordHashCommonFamily.codeCapacity+87*WordHashCommonPrimitiveCallBudget.familyWork+29

theorem family_warm_correct_cost (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (state : State (WordHashCommonFamily.layout dataWidth))
    (logical : WordHashCommonRAM.Typed (WordHashCommonFamily.layout dataWidth))
    (h : WordHashCommonRAM.Rep (WordHashCommonFamily.layout dataWidth) state.core.memory logical)
    (base : state.base=word (width (WordHashCommonFamily.layout dataWidth)) (2^dataWidth))
    (mask : state.mask=word (width (WordHashCommonFamily.layout dataWidth)) (2^dataWidth-1)) :
    let layout:=WordHashCommonFamily.layout dataWidth
    let program:=WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)
    WordHashCommonFrontends.project layout (warm layout program state).1.core.memory=(WordHashCompiledBody.run program logical.core).store ∧
    (warm layout program state).1.base=state.base ∧ (warm layout program state).1.mask=state.mask ∧
    (warm layout program state).2≤allowance := by
  have he:=WordHashCommonSource.compiled_size dataWidth (WordHashCommonFamily.source entry)
  have hs:=WordHashCommonFamily.source_size entry
  have room : WordHashCodeCompile.size (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry))≤
      (WordHashCommonFamily.layout dataWidth).length := by rw [he];exact hs
  have fits : WordHashCodeCompile.size (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry))<
      2^(WordHashCommonFamily.layout dataWidth).addressWidth := by rw [he];exact WordHashCommonFamily.source_fits dataWidth entry
  have hc:=warm_correct_cost (WordHashCommonFamily.layout dataWidth) _ state logical h room fits base mask
  refine ⟨hc.1,hc.2.1,hc.2.2.1,?_⟩
  have hb:=WordHashCommonPrimitiveCallBudget.selected_family_bound dataWidth entry logical
  have hm:=Nat.mul_le_mul_left 87 hb
  have hn:=Nat.mul_le_mul_left 42 room
  change _≤42*WordHashCommonFamily.codeCapacity at hn
  have cost:=hc.2.2.2
  change (warm (WordHashCommonFamily.layout dataWidth)
    (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)) state).2≤
      42*WordHashCodeCompile.size (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry))+
        87*(WordHashCompiledBody.selected (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)) logical.core).2+29 at cost
  unfold allowance
  omega

end DynamicLexBFS.WordHashCommonGeneratedCall
