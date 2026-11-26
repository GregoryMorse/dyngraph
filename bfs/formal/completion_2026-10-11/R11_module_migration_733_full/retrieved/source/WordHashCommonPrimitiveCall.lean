module
public import WordHashCommonPrimitiveLoop

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonPrimitiveCall
open WordHashLookupPacket (word word_value)
open WordHashCommonLayout (Layout controlAddress)
open WordHashCommonRAM (Memory Typed Rep write control)

-- Only the execution stage is counted here. Source/image preparation and its
-- allocation are visible inputs to this stage and still require their charge.
def runStage (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth)
    (memory : Memory layout) (registers : WordHashCommonPrimitive.Bank layout) :=
  WordHashCommonPrimitiveLoop.profile layout ⟨WordHashCommonInvoke.ready layout program memory,registers⟩

theorem ready_facts (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth)
    (memory : Memory layout) (state : Typed layout) (h : Rep layout memory state)
    (room : WordHashCodeCompile.size program≤layout.length) (fits : WordHashCodeCompile.size program<2^layout.addressWidth) :
    let stop:=word layout.addressWidth (WordHashCodeCompile.size program)
    let cells:=WordHashWideCompile.compile 0 stop program
    let prepared:=WordHashCommonInvoke.ready layout program memory
    Rep layout prepared ⟨state.core,word layout.addressWidth 0⟩ ∧
      WordHashCommonRun.ProgramLoaded layout prepared (WordHashWideMachine.image cells) cells.length ∧
      prepared (controlAddress layout 1)=control layout stop ∧ prepared (controlAddress layout 2)=control layout stop := by
  let stop:=word layout.addressWidth (WordHashCodeCompile.size program)
  let cells:=WordHashWideCompile.compile 0 stop program
  let rom:=WordHashWideMachine.image cells
  let image:=WordHashCommonImage.install layout memory 0 cells
  let entry:=write image (controlAddress layout 0) (control layout (word layout.addressWidth 0))
  let stopping:=write entry (controlAddress layout 1) (control layout stop)
  let prepared:=write stopping (controlAddress layout 2) (control layout stop)
  have hc : cells.length=WordHashCodeCompile.size program := WordHashWideCompile.compile_length _ _ _
  have shared:=WordHashCommonImage.install_loaded layout memory 0 cells (by rw [Nat.zero_add,hc];exact room)
  have typed:=WordHashWideMachine.image_loaded cells (by rw [hc];exact fits)
  have loaded:=WordHashCommonRun.image_program layout image rom cells shared typed
  have imageRep:=WordHashCommonImage.install_rep h 0 cells (by rw [Nat.zero_add,hc];exact room)
  have entryRep:=WordHashCommonRAM.write_pc imageRep (word layout.addressWidth 0)
  have stoppingRep:=WordHashCommonRun.write_control_rep entryRep 1 (by decide) (by decide) (control layout stop)
  have preparedRep:=WordHashCommonRun.write_control_rep stoppingRep 2 (by decide) (by decide) (control layout stop)
  have entryLoaded:=WordHashCommonRun.program_transport (by rw [hc];exact room) (WordHashCommonRun.write_control_code layout image 0 (by decide) (control layout (word layout.addressWidth 0))) loaded
  have stoppingLoaded:=WordHashCommonRun.program_transport (by rw [hc];exact room) (WordHashCommonRun.write_control_code layout entry 1 (by decide) (control layout stop)) entryLoaded
  have preparedLoaded:=WordHashCommonRun.program_transport (by rw [hc];exact room) (WordHashCommonRun.write_control_code layout stopping 2 (by decide) (control layout stop)) stoppingLoaded
  have hs : prepared (controlAddress layout 1)=control layout stop := by
    dsimp only [prepared,stopping]
    rw [WordHashCommonRAM.write_other _ _ _ _ (WordHashCommonPersistence.control_ne layout 1 2 (by decide) (by decide) (by decide))]
    exact WordHashCommonRAM.write_same _ _ _
  exact ⟨preparedRep,preparedLoaded,hs,WordHashCommonRAM.write_same _ _ _⟩

theorem run_stage_correct_cost (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth)
    (memory : Memory layout) (state : Typed layout) (h : Rep layout memory state)
    (registers : WordHashCommonPrimitive.Bank layout)
    (room : WordHashCodeCompile.size program≤layout.length) (fits : WordHashCodeCompile.size program<2^layout.addressWidth) :
    WordHashCommonFrontends.project layout (runStage layout program memory registers).1.memory=
      (WordHashCompiledBody.run program state.core).store ∧
      (runStage layout program memory registers).2≤87*(WordHashCompiledBody.selected program state.core).2+8 := by
  constructor
  · have he:=WordHashCommonPrimitiveLoop.profile_erasure layout
      (⟨WordHashCommonInvoke.ready layout program memory,registers⟩ : WordHashCommonPrimitive.Machine layout)
    dsimp only [runStage]
    rw [he]
    exact WordHashCommonFrontends.invoke_project layout program memory state h room fits
  · let stop:=word layout.addressWidth (WordHashCodeCompile.size program)
    let cells:=WordHashWideCompile.compile 0 stop program
    let rom:=WordHashWideMachine.image cells
    have hc : cells.length=WordHashCodeCompile.size program := WordHashWideCompile.compile_length _ _ _
    obtain ⟨preparedRep,preparedLoaded,hs,hf⟩:=ready_facts layout program memory state h room fits
    have typed:=WordHashWideMachine.image_loaded cells (by rw [hc];exact fits)
    have path:=WordHashWideCompile.compile_path rom 0 stop program state.core typed (by omega)
    have path':=WordHashWideMachine.path_mono rom (WordHashWideMachine.Inside 0 (WordHashCodeCompile.size program))
      (fun pc=>pc.val<cells.length) (by intro pc hi;obtain ⟨_,hh⟩:=hi;rw [Nat.zero_add,←hc] at hh;exact hh) path
    have hv : stop.val=WordHashCodeCompile.size program := word_value _ _ fits
    have hp:=WordHashCommonPrimitiveLoop.profile_path rom cells.length (by rw [hc];exact room) stop stop path'
      (by intro pc active same;have he:=congrArg (fun value : WordHashLookupPacket.Word layout.addressWidth=>value.val) same;rw [hv] at he;rw [hc] at active;omega)
      rfl (by rw [hv];exact WordHashCodeCompile.visits_size program state.core)
      (machine:=⟨WordHashCommonInvoke.ready layout program memory,registers⟩) preparedRep preparedLoaded hs hf
    have hvv:=WordHashCodeCompile.visits_selected program state.core
    change (runStage layout program memory registers).2≤_ at hp
    omega

end DynamicLexBFS.WordHashCommonPrimitiveCall
