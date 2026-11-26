module
public import WordHashCommonPrimitiveInstall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonPrimitiveInstalledCall
open WordHashCommonLayout (Layout)
open WordHashCommonPrimitive (Machine execute)

-- Counts actual literal-image installation and execution. The meta-level
-- construction of the compiled image and loader program is NOT charged here.
def profile (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (state : Machine layout) : Machine layout × Nat :=
  let installed:=execute (WordHashCommonPrimitiveInstall.ready layout program) state
  let called:=WordHashCommonPrimitiveLoop.profile layout installed.1
  (called.1,installed.2.length+called.2)

theorem correct_cost (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth)
    (state : Machine layout) (logical : WordHashCommonRAM.Typed layout) (h : WordHashCommonRAM.Rep layout state.memory logical)
    (room : WordHashCodeCompile.size program≤layout.length) (fits : WordHashCodeCompile.size program<2^layout.addressWidth) :
    WordHashCommonFrontends.project layout (profile layout program state).1.memory=
      (WordHashCompiledBody.run program logical.core).store ∧
      (profile layout program state).2≤18*WordHashCodeCompile.size program+87*(WordHashCompiledBody.selected program logical.core).2+17 := by
  let installed:=(execute (WordHashCommonPrimitiveInstall.ready layout program) state).1
  have hm:=WordHashCommonPrimitiveInstall.ready_memory layout program state
  have hl:=WordHashCommonPrimitiveInstall.ready_length layout program state
  have called:=WordHashCommonPrimitiveCall.run_stage_correct_cost layout program state.memory logical h installed.registers room fits
  dsimp only [WordHashCommonPrimitiveCall.runStage] at called
  rw [←hm] at called
  constructor
  · exact called.1
  · change (execute (WordHashCommonPrimitiveInstall.ready layout program) state).2.length+
      (WordHashCommonPrimitiveLoop.profile layout installed).2≤_
    rw [hl]
    have hc:=called.2
    change (WordHashCommonPrimitiveLoop.profile layout installed).2≤87*(WordHashCompiledBody.selected program logical.core).2+8 at hc
    omega

theorem family_cost (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (state : Machine (WordHashCommonFamily.layout dataWidth)) (logical : WordHashCommonRAM.Typed (WordHashCommonFamily.layout dataWidth))
    (h : WordHashCommonRAM.Rep (WordHashCommonFamily.layout dataWidth) state.memory logical) :
    let program:=WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)
    WordHashCommonFrontends.project (WordHashCommonFamily.layout dataWidth)
      (profile (WordHashCommonFamily.layout dataWidth) program state).1.memory=(WordHashCompiledBody.run program logical.core).store ∧
      (profile (WordHashCommonFamily.layout dataWidth) program state).2≤18*WordHashCommonFamily.codeCapacity+
        87*(WordHashCompiledBody.selected program logical.core).2+17 := by
  have hs:=WordHashCommonFamily.source_size entry
  have he:=WordHashCommonSource.compiled_size dataWidth (WordHashCommonFamily.source entry)
  have room : WordHashCodeCompile.size (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry))≤
      (WordHashCommonFamily.layout dataWidth).length := by rw [he];exact hs
  have fits : WordHashCodeCompile.size (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry))<
      2^(WordHashCommonFamily.layout dataWidth).addressWidth := by rw [he];exact WordHashCommonFamily.source_fits dataWidth entry
  have hc:=correct_cost (WordHashCommonFamily.layout dataWidth) _ state logical h room fits
  constructor
  · exact hc.1
  · change (profile (WordHashCommonFamily.layout dataWidth)
      (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)) state).2≤
        18*WordHashCommonFamily.codeCapacity+
          87*(WordHashCompiledBody.selected (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)) logical.core).2+17
    have ht:=hc.2
    change (profile (WordHashCommonFamily.layout dataWidth)
      (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)) state).2≤
        18*WordHashCodeCompile.size (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry))+
          87*(WordHashCompiledBody.selected (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)) logical.core).2+17 at ht
    have hm:=Nat.mul_le_mul_left 18 room
    change _≤18*WordHashCommonFamily.codeCapacity at hm
    omega

end DynamicLexBFS.WordHashCommonPrimitiveInstalledCall
