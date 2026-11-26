module
public import WordHashCommonRun

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonInvoke
open WordHashLookupPacket (Word word word_value)
open WordHashCommonLayout (Layout width controlAddress)
open WordHashCommonRAM (Memory Typed Rep write control data)

def ready (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (memory : Memory layout) : Memory layout :=
  let stop:=word layout.addressWidth (WordHashCodeCompile.size program)
  let cells:=WordHashWideCompile.compile 0 stop program
  let image:=WordHashCommonImage.install layout memory 0 cells
  let entry:=write image (controlAddress layout 0) (control layout (word layout.addressWidth 0))
  let stopping:=write entry (controlAddress layout 1) (control layout stop)
  write stopping (controlAddress layout 2) (control layout stop)

def invoke (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (memory : Memory layout) : Memory layout :=
  WordHashCommonRun.run layout (ready layout program memory)

theorem invoke_correct (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth)
    (memory : Memory layout) (state : Typed layout) (h : Rep layout memory state)
    (room : WordHashCodeCompile.size program≤layout.length)
    (fits : WordHashCodeCompile.size program<2^layout.addressWidth) :
    Rep layout (invoke layout program memory)
      ⟨WordHashCompiledBody.run program state.core,word layout.addressWidth (WordHashCodeCompile.size program)⟩ := by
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
  have hf : prepared (controlAddress layout 2)=control layout stop := WordHashCommonRAM.write_same _ _ _
  have path:=WordHashWideCompile.compile_path rom 0 stop program state.core typed (by omega)
  have path':=WordHashWideMachine.path_mono rom (WordHashWideMachine.Inside 0 (WordHashCodeCompile.size program))
    (fun pc=>pc.val<cells.length) (by intro pc hi;obtain ⟨_,hh⟩:=hi;rw [Nat.zero_add,←hc] at hh;exact hh) path
  have hv : stop.val=WordHashCodeCompile.size program := word_value _ _ fits
  have hp:=WordHashCommonRun.run_path rom cells.length (by rw [hc];exact room) stop stop path'
    (by intro pc active same;have he:=congrArg (fun value : Word layout.addressWidth=>value.val) same;rw [hv] at he;rw [hc] at active;omega)
    rfl (by rw [hv];exact WordHashCodeCompile.visits_size program state.core) preparedRep preparedLoaded hs hf
  exact hp

theorem ABI_correct (dataWidth : Nat) (code : WordHashMachineABI.Code)
    (memory : Memory (WordHashCommonLayout.ABI dataWidth code)) (state : Typed (WordHashCommonLayout.ABI dataWidth code))
    (h : Rep (WordHashCommonLayout.ABI dataWidth code) memory state) :
    (∀ address,invoke (WordHashCommonLayout.ABI dataWidth code) (WordHashCompiledBody.compile dataWidth code) memory
      (data (WordHashCommonLayout.ABI dataWidth code) address)=
      data (WordHashCommonLayout.ABI dataWidth code) ((WordHashCompiledDispatch.ABI code state.core.store).heap address)) ∧
    (∀ location,invoke (WordHashCommonLayout.ABI dataWidth code) (WordHashCompiledBody.compile dataWidth code) memory
      (WordHashCommonLayout.registerAddress (WordHashCommonLayout.ABI dataWidth code) location)=
      data (WordHashCommonLayout.ABI dataWidth code) ((WordHashCompiledDispatch.ABI code state.core.store).registers location)) := by
  have hr:=invoke_correct (WordHashCommonLayout.ABI dataWidth code) (WordHashCompiledBody.compile dataWidth code) memory state h (Nat.le_refl _)
    (WordHashCompiledDispatch.address_fits _)
  have he : (WordHashCompiledBody.run (WordHashCompiledBody.compile dataWidth code) state.core).store=
      WordHashCompiledDispatch.ABI code state.core.store :=
    (WordHashCompiledBody.compile_correct code state.core (by change WordHashCompiledBody.need code≤WordHashCompiledBody.need code+1;omega)).trans
      (WordHashCompiledDispatch.ABI_erasure code state.core.store).symm
  constructor
  · intro address
    have hv:=hr.heap address
    change _=data (WordHashCommonLayout.ABI dataWidth code) ((WordHashCompiledBody.run (WordHashCompiledBody.compile dataWidth code) state.core).store.heap address) at hv
    rw [he] at hv
    exact hv
  · intro location
    have hv:=hr.registers location
    change _=data (WordHashCommonLayout.ABI dataWidth code) ((WordHashCompiledBody.run (WordHashCompiledBody.compile dataWidth code) state.core).store.registers location) at hv
    rw [he] at hv
    exact hv

end DynamicLexBFS.WordHashCommonInvoke
