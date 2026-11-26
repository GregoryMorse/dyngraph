module
public import WordHashCommonROMSourceFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMSourceStage
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width controlAddress)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonRAM (Memory Typed Rep write control)

theorem prepared_facts (dataWidth : Nat)
    (program : WordHashCompiledBody.Program dataWidth) (memory : Memory (layout dataWidth budget))
    (logical : Typed (layout dataWidth budget)) (h : Rep (layout dataWidth budget) memory logical)
    (value : Word (width (layout dataWidth budget)))
    (room : WordHashCodeCompile.size program≤(layout dataWidth budget).length)
    (fits : WordHashCodeCompile.size program<2^(layout dataWidth budget).addressWidth) :
    let cfg:=layout dataWidth budget
    let stop:=word cfg.addressWidth (WordHashCodeCompile.size program)
    let cells:=WordHashWideCompile.compile 0 stop program
    let prepared:=write (WordHashCommonInvoke.ready cfg program memory)
      (WordHashCommonROMFetch.headerAddress dataWidth budget) value
    Rep cfg prepared ⟨logical.core,word cfg.addressWidth 0⟩ ∧
      WordHashCommonRun.ProgramLoaded cfg prepared (WordHashWideMachine.image cells) cells.length ∧
      prepared (controlAddress cfg 1)=control cfg stop ∧ prepared (controlAddress cfg 2)=control cfg stop := by
  let cfg:=layout dataWidth budget
  let stop:=word cfg.addressWidth (WordHashCodeCompile.size program)
  let cells:=WordHashWideCompile.compile 0 stop program
  let before:=WordHashCommonInvoke.ready cfg program memory
  let after:=write before (WordHashCommonROMFetch.headerAddress dataWidth budget) value
  obtain ⟨hr,hl,hs,hf⟩:=WordHashCommonPrimitiveCall.ready_facts cfg program memory logical h room fits
  have same : WordHashCommonPersistence.CodeEq cfg before after := by
    intro target inside
    exact WordHashCommonRAM.write_other (layout:=cfg) _ _ _ _
      (WordHashCommonROMLayout.outside_old_region dataWidth budget WordHashCommonROMFetch.headerOffset
        WordHashCommonROMFetch.header_room .code target inside)
  have rep:=WordHashCommonROMLayout.write_rep dataWidth budget WordHashCommonROMFetch.headerOffset
    WordHashCommonROMFetch.header_room before _ hr value
  have loaded:=WordHashCommonRun.program_transport
    (show cells.length≤cfg.length by rw [WordHashWideCompile.compile_length];exact room) same hl
  refine ⟨rep,loaded,?_,?_⟩
  · change write before _ value (controlAddress cfg 1)=_
    exact (WordHashCommonRAM.write_other (layout:=cfg) before (WordHashCommonROMFetch.headerAddress dataWidth budget) value (controlAddress cfg 1)
      (WordHashCommonROMLayout.outside_old_region dataWidth budget WordHashCommonROMFetch.headerOffset
        WordHashCommonROMFetch.header_room .control _ (WordHashCommonLayout.control_within cfg 1 (by decide)))).trans hs
  · change write before _ value (controlAddress cfg 2)=_
    exact (WordHashCommonRAM.write_other (layout:=cfg) before (WordHashCommonROMFetch.headerAddress dataWidth budget) value (controlAddress cfg 2)
      (WordHashCommonROMLayout.outside_old_region dataWidth budget WordHashCommonROMFetch.headerOffset
        WordHashCommonROMFetch.header_room .control _ (WordHashCommonLayout.control_within cfg 2 (by decide)))).trans hf

theorem stage_correct_cost_frame (dataWidth : Nat) (program : WordHashCompiledBody.Program dataWidth)
    (memory : Memory (layout dataWidth budget)) (logical : Typed (layout dataWidth budget))
    (h : Rep (layout dataWidth budget) memory logical)
    (value : Word (width (layout dataWidth budget)))
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget))
    (prepared : machine.memory=write (WordHashCommonInvoke.ready (layout dataWidth budget) program memory)
      (WordHashCommonROMFetch.headerAddress dataWidth budget) value)
    (room : WordHashCodeCompile.size program≤(layout dataWidth budget).length)
    (fits : WordHashCodeCompile.size program<2^(layout dataWidth budget).addressWidth) :
    Rep (layout dataWidth budget) (WordHashCommonPrimitiveLoop.profile (layout dataWidth budget) machine).1.memory
      ⟨WordHashCompiledBody.run program logical.core,word (layout dataWidth budget).addressWidth (WordHashCodeCompile.size program)⟩ ∧
    (WordHashCommonPrimitiveLoop.profile (layout dataWidth budget) machine).2≤
      87*(WordHashCompiledBody.selected program logical.core).2+8 ∧
    (∀ address : Word (width (layout dataWidth budget)),WordHashCommonLayout.past (layout dataWidth budget)≤address.val →
      (WordHashCommonPrimitiveLoop.profile (layout dataWidth budget) machine).1.memory address=machine.memory address) := by
  let cfg:=layout dataWidth budget
  let stop:=word cfg.addressWidth (WordHashCodeCompile.size program)
  let cells:=WordHashWideCompile.compile 0 stop program
  let rom:=WordHashWideMachine.image cells
  have hc : cells.length=WordHashCodeCompile.size program := WordHashWideCompile.compile_length _ _ _
  have facts:=prepared_facts dataWidth program memory logical h value room fits
  change Rep cfg (write (WordHashCommonInvoke.ready cfg program memory) _ value) _ ∧ _ at facts
  rw [←prepared] at facts
  obtain ⟨hr,hl,hs,hf⟩:=facts
  have typed:=WordHashWideMachine.image_loaded cells (show cells.length<2^cfg.addressWidth by rw [hc];exact fits)
  have path:=WordHashWideCompile.compile_path rom 0 stop program logical.core typed
    (by simpa only [Nat.zero_add] using fits)
  have path':=WordHashWideMachine.path_mono rom (WordHashWideMachine.Inside 0 (WordHashCodeCompile.size program))
    (fun pc=>pc.val<cells.length) (by intro pc hi;obtain ⟨_,hh⟩:=hi;rw [Nat.zero_add,←hc] at hh;exact hh) path
  have hv : stop.val=WordHashCodeCompile.size program := WordHashLookupPacket.word_value _ _ fits
  have outside : ∀ pc,pc.val<cells.length → pc≠stop := by
    intro pc active same
    have he:=congrArg (fun value : Word cfg.addressWidth=>value.val) same
    rw [hv] at he
    rw [hc] at active
    omega
  have enough : (WordHashCodeCompile.visits program logical.core)≤stop.val := by
    rw [hv]
    exact WordHashCodeCompile.visits_size program logical.core
  have hp:=WordHashCommonRun.run_path rom cells.length (by rw [hc];exact room) stop stop path'
    outside rfl enough hr hl hs hf
  have hn:=WordHashCommonPrimitiveLoop.profile_path rom cells.length (by rw [hc];exact room) stop stop path'
    outside rfl enough (machine:=machine) hr hl hs hf
  refine ⟨?_,?_,?_⟩
  · rw [WordHashCommonPrimitiveLoop.profile_erasure]
    exact hp
  · have selected:=WordHashCodeCompile.visits_selected program logical.core
    change (WordHashCommonPrimitiveLoop.profile cfg machine).2≤87*(WordHashCompiledBody.selected program logical.core).2+8
    omega
  · intro address extra
    rw [WordHashCommonPrimitiveLoop.profile_erasure]
    exact WordHashCommonROMSourceFrame.run_path_extra rom cells.length (by rw [hc];exact room) stop stop path'
      outside rfl enough hr hl hs hf address extra

end DynamicLexBFS.WordHashCommonROMSourceStage
