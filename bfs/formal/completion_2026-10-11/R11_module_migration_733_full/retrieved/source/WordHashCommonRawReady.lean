module
public import WordHashCommonRawFields

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonRawReady
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width)
open WordHashCommonMetadataMachine (State Program run execute)
open WordHashCommonSourceTemplate (specialize)
open WordHashCommonRawCompile (size compile)

def image (layout : Layout) (program : WordHashCommonSourceTemplate.Program) : Program layout :=
  WordHashCommonRawFields.image layout 0 (compile 0 (size program) program)

def ready (layout : Layout) (program : WordHashCommonSourceTemplate.Program) : Program layout :=
  .sequence (image layout program) (WordHashCommonGeneratedCall.controls layout (word layout.addressWidth (size program)))

theorem ready_correct (layout : Layout) (program : WordHashCommonSourceTemplate.Program) (state : State layout)
    (fits : size program<2^layout.addressWidth)
    (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    (execute (ready layout program) state).1.core.memory=
      WordHashCommonInvoke.ready layout (specialize layout.dataWidth program) state.core.memory ∧
    (execute (ready layout program) state).1.base=state.base ∧
    (execute (ready layout program) state).1.mask=state.mask := by
  have hi:=WordHashCommonRawFields.image_correct layout 0 (compile 0 (size program) program) (size program) state fits
    (WordHashCommonRawCompile.compile_targets 0 _ _ program (Nat.le_refl _) (by omega)) base mask
  rw [WordHashCommonRawCompile.compile_specializes] at hi
  have hc:=WordHashCommonGeneratedCall.controls_correct layout (word layout.addressWidth (size program))
    (run (image layout program) state) (hi.2.1.trans base) (hi.2.2.trans mask)
  simp only [WordHashCommonMetadataMachine.execute_erasure]
  dsimp only [ready,run]
  refine ⟨?_,hc.2.1.trans hi.2.1,hc.2.2.trans hi.2.2⟩
  rw [hc.1]
  dsimp only [image]
  rw [hi.1]
  simp only [WordHashCommonInvoke.ready,WordHashCommonRawCompile.size_specializes]

theorem ready_cost (layout : Layout) (program : WordHashCommonSourceTemplate.Program) (state : State layout) :
    (execute (ready layout program) state).2.length≤42*size program+21 := by
  have hi:=WordHashCommonRawFields.image_cost layout 0 (compile 0 (size program) program) state
  rw [WordHashCommonRawCompile.compile_length] at hi
  change (execute (image layout program) state).2.length≤42*size program at hi
  have hc:=WordHashCommonGeneratedCall.controls_cost layout (word layout.addressWidth (size program))
    (execute (image layout program) state).1
  change ((execute (image layout program) state).2++
    (execute (WordHashCommonGeneratedCall.controls layout (word layout.addressWidth (size program)))
      (execute (image layout program) state).1).2).length≤_
  rw [List.length_append]
  omega

-- The runtime input is now a width-independent raw program. The existing
-- typed program and typed cells occur only in the refinement statements.
def warm (layout : Layout) (program : WordHashCommonSourceTemplate.Program) (state : State layout) : State layout × Nat :=
  let installed:=execute (ready layout program) state
  let called:=WordHashCommonPrimitiveLoop.profile layout installed.1.core
  ({installed.1 with core:=called.1},installed.2.length+called.2)

theorem warm_parts (layout : Layout) (program : WordHashCommonSourceTemplate.Program) (state : State layout) :
    (warm layout program state).1.core.memory=
      (WordHashCommonPrimitiveLoop.profile layout (execute (ready layout program) state).1.core).1.memory ∧
    (warm layout program state).1.base=(execute (ready layout program) state).1.base ∧
    (warm layout program state).1.mask=(execute (ready layout program) state).1.mask ∧
    (warm layout program state).2=(execute (ready layout program) state).2.length+
      (WordHashCommonPrimitiveLoop.profile layout (execute (ready layout program) state).1.core).2 := ⟨rfl,rfl,rfl,rfl⟩

theorem warm_memory (layout : Layout) (program : WordHashCommonSourceTemplate.Program) (state : State layout)
    (fits : size program<2^layout.addressWidth)
    (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    (warm layout program state).1.core.memory=
      WordHashCommonInvoke.invoke layout (specialize layout.dataWidth program) state.core.memory := by
  rw [(warm_parts layout program state).1,WordHashCommonPrimitiveLoop.profile_erasure,
    (ready_correct layout program state fits base mask).1]
  rfl

theorem warm_correct_cost (layout : Layout) (program : WordHashCommonSourceTemplate.Program)
    (state : State layout) (logical : WordHashCommonRAM.Typed layout)
    (h : WordHashCommonRAM.Rep layout state.core.memory logical)
    (room : size program≤layout.length) (fits : size program<2^layout.addressWidth)
    (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    WordHashCommonRAM.Rep layout (warm layout program state).1.core.memory
      ⟨WordHashCompiledBody.run (specialize layout.dataWidth program) logical.core,
        word layout.addressWidth (size program)⟩ ∧
    (warm layout program state).1.base=state.base ∧ (warm layout program state).1.mask=state.mask ∧
    (warm layout program state).2≤42*size program+
      87*(WordHashCompiledBody.selected (specialize layout.dataWidth program) logical.core).2+29 := by
  let installed:=(execute (ready layout program) state).1
  have hi:=ready_correct layout program state fits base mask
  have hp:=warm_parts layout program state
  have hr : WordHashCodeCompile.size (specialize layout.dataWidth program)≤layout.length := by
    rw [WordHashCommonRawCompile.size_specializes];exact room
  have hf : WordHashCodeCompile.size (specialize layout.dataWidth program)<2^layout.addressWidth := by
    rw [WordHashCommonRawCompile.size_specializes];exact fits
  have machine:=WordHashCommonGeneratedCall.machine_rebuild layout installed.core _ hi.1
  have moved:=congrArg (WordHashCommonPrimitiveLoop.profile layout) machine
  have called:=WordHashCommonPrimitiveCall.run_stage_correct_cost layout (specialize layout.dataWidth program)
    state.core.memory logical h installed.core.registers hr hf
  dsimp only [WordHashCommonPrimitiveCall.runStage] at called
  rw [moved] at called
  refine ⟨?_,hp.2.1.trans hi.2.1,hp.2.2.1.trans hi.2.2,?_⟩
  · rw [warm_memory layout program state fits base mask]
    have rep:=WordHashCommonInvoke.invoke_correct layout (specialize layout.dataWidth program) state.core.memory logical h hr hf
    rw [WordHashCommonRawCompile.size_specializes] at rep
    exact rep
  · rw [hp.2.2.2]
    change (execute (ready layout program) state).2.length+(WordHashCommonPrimitiveLoop.profile layout installed.core).2≤_
    have hl:=ready_cost layout program state
    have hc:=called.2
    change (WordHashCommonPrimitiveLoop.profile layout installed.core).2≤
      87*(WordHashCompiledBody.selected (specialize layout.dataWidth program) logical.core).2+8 at hc
    omega

theorem family_correct_cost (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (state : State (WordHashCommonFamily.layout dataWidth))
    (logical : WordHashCommonRAM.Typed (WordHashCommonFamily.layout dataWidth))
    (h : WordHashCommonRAM.Rep (WordHashCommonFamily.layout dataWidth) state.core.memory logical)
    (base : state.base=word (width (WordHashCommonFamily.layout dataWidth)) (2^dataWidth))
    (mask : state.mask=word (width (WordHashCommonFamily.layout dataWidth)) (2^dataWidth-1)) :
    WordHashCommonFrontends.project (WordHashCommonFamily.layout dataWidth)
      (warm (WordHashCommonFamily.layout dataWidth) (WordHashCommonSourceTemplate.family entry) state).1.core.memory=
        (WordHashCommonSource.reference (WordHashCommonFamily.source entry) logical.core.store).1 ∧
    (warm (WordHashCommonFamily.layout dataWidth) (WordHashCommonSourceTemplate.family entry) state).1.base=state.base ∧
    (warm (WordHashCommonFamily.layout dataWidth) (WordHashCommonSourceTemplate.family entry) state).1.mask=state.mask ∧
    (warm (WordHashCommonFamily.layout dataWidth) (WordHashCommonSourceTemplate.family entry) state).2≤WordHashCommonGeneratedCall.allowance := by
  let layout:=WordHashCommonFamily.layout dataWidth
  let program:=WordHashCommonSourceTemplate.family entry
  have hs:=WordHashCommonFamily.source_size entry
  have he:=WordHashCommonRawCompile.family_size entry
  have room : size program≤layout.length := by rw [he];exact hs
  have fits : size program<2^layout.addressWidth := by rw [he];exact WordHashCommonFamily.source_fits dataWidth entry
  have hc:=warm_correct_cost layout program state logical h room fits base mask
  constructor
  · rw [warm_memory layout program state fits base mask,WordHashCommonSourceTemplate.family_specializes]
    exact WordHashCommonSource.native_correct layout (WordHashCommonFamily.source entry) state.core.memory logical h
      (WordHashCommonFamily.source_scratch entry) hs (WordHashCommonFamily.source_fits dataWidth entry)
  refine ⟨hc.2.1,hc.2.2.1,?_⟩
  have cost:=hc.2.2.2
  change (warm (WordHashCommonFamily.layout dataWidth) (WordHashCommonSourceTemplate.family entry) state).2≤
    42*size (WordHashCommonSourceTemplate.family entry)+
      87*(WordHashCompiledBody.selected (specialize dataWidth (WordHashCommonSourceTemplate.family entry)) logical.core).2+29 at cost
  rw [WordHashCommonSourceTemplate.family_specializes] at cost
  have hb:=WordHashCommonPrimitiveCallBudget.selected_family_bound dataWidth entry logical
  have hm:=Nat.mul_le_mul_left 87 hb
  have hn:=Nat.mul_le_mul_left 42 room
  change 42*size (WordHashCommonSourceTemplate.family entry)≤42*WordHashCommonFamily.codeCapacity at hn
  unfold WordHashCommonGeneratedCall.allowance
  omega

def cold (layout : Layout) (program : WordHashCommonSourceTemplate.Program) (state : State layout) : State layout × Nat :=
  let initialized:=WordHashCommonMetadataMachine.start layout state
  let called:=warm layout program initialized.1
  (called.1,initialized.2+called.2)

theorem family_cold_correct_cost (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (state : State (WordHashCommonFamily.layout dataWidth))
    (logical : WordHashCommonRAM.Typed (WordHashCommonFamily.layout dataWidth))
    (h : WordHashCommonRAM.Rep (WordHashCommonFamily.layout dataWidth) state.core.memory logical) :
    WordHashCommonFrontends.project (WordHashCommonFamily.layout dataWidth)
      (cold (WordHashCommonFamily.layout dataWidth) (WordHashCommonSourceTemplate.family entry) state).1.core.memory=
        (WordHashCommonSource.reference (WordHashCommonFamily.source entry) logical.core.store).1 ∧
    (cold (WordHashCommonFamily.layout dataWidth) (WordHashCommonSourceTemplate.family entry) state).1.base=
      word (width (WordHashCommonFamily.layout dataWidth)) (2^dataWidth) ∧
    (cold (WordHashCommonFamily.layout dataWidth) (WordHashCommonSourceTemplate.family entry) state).1.mask=
      word (width (WordHashCommonFamily.layout dataWidth)) (2^dataWidth-1) ∧
    (cold (WordHashCommonFamily.layout dataWidth) (WordHashCommonSourceTemplate.family entry) state).2≤
      6*dataWidth+8+WordHashCommonGeneratedCall.allowance := by
  let layout:=WordHashCommonFamily.layout dataWidth
  have hi:=WordHashCommonMetadataMachine.initialized layout state
  have hr : WordHashCommonRAM.Rep layout (WordHashCommonMetadataMachine.start layout state).1.core.memory logical := by rw [hi.1];exact h
  have hc:=family_correct_cost dataWidth entry (WordHashCommonMetadataMachine.start layout state).1 logical hr hi.2.1 hi.2.2.1
  refine ⟨hc.1,hc.2.1.trans hi.2.1,hc.2.2.1.trans hi.2.2.1,?_⟩
  change (WordHashCommonMetadataMachine.start layout state).2+
    (warm layout (WordHashCommonSourceTemplate.family entry) (WordHashCommonMetadataMachine.start layout state).1).2≤_
  have bound:=hi.2.2.2
  change (WordHashCommonMetadataMachine.start layout state).2=6*dataWidth+8 at bound
  rw [bound]
  exact Nat.add_le_add_left hc.2.2.2 _

end DynamicLexBFS.WordHashCommonRawReady
