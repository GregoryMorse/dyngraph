module
public import WordHashCommonROMSourceMemory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMSourceFrame
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width past controlAddress)
open WordHashCommonRAM (Memory Typed Rep control write)

theorem outside_region (cfg : Layout) (address : Word (width cfg)) (extra : past cfg≤address.val)
    (region : WordHashCommonLayout.Region) (target : Word (width cfg))
    (inside : WordHashCommonLayout.Within cfg region target) : address≠target := by
  intro same
  have before:=WordHashCommonROMLayout.old_region_before cfg region target inside
  rw [same] at extra
  omega

theorem step_extra {cfg : Layout} {memory : Memory cfg} {state : Typed cfg} (h : Rep cfg memory state)
    (active : state.pc.val<cfg.length) (cell : WordHashCommonImage.Cell cfg)
    (loaded : WordHashCommonCode.Loaded cfg memory state.pc.val cell)
    (address : Word (width cfg)) (extra : past cfg≤address.val) :
    WordHashCommonCode.step cfg memory address=memory address := by
  apply WordHashCommonPersistence.step_readonly h active cell loaded address
  · exact outside_region cfg address extra .control _ (WordHashCommonLayout.control_within cfg 0 (by decide))
  · intro index
    exact outside_region cfg address extra .scratch _ (WordHashCommonLayout.scratch_within cfg _)
  · intro location
    exact outside_region cfg address extra .registers _ (WordHashCommonLayout.register_within cfg location)
  · intro target
    exact outside_region cfg address extra .heap _ (WordHashCommonRAM.data_within cfg target)

theorem advance_extra {cfg : Layout} {memory : Memory cfg} {state : Typed cfg} (h : Rep cfg memory state)
    (active : state.pc.val<cfg.length) (cell : WordHashCommonImage.Cell cfg)
    (loaded : WordHashCommonCode.Loaded cfg memory state.pc.val cell)
    (address : Word (width cfg)) (extra : past cfg≤address.val) :
    WordHashCommonRun.advance cfg memory address=memory address := by
  rw [WordHashCommonRun.advance,WordHashCommonRAM.write_other (layout:=cfg) _ _ _ _
    (outside_region cfg address extra .control _ (WordHashCommonLayout.control_within cfg 2 (by decide)))]
  exact step_extra h active cell loaded address extra

theorem run_path_extra {cfg : Layout} (rom : WordHashWideMachine.ROM cfg.dataWidth cfg.addressWidth)
    (count : Nat) (fits : count≤cfg.length) (stop fuel : Word cfg.addressWidth) {n : Nat} {initial final : Typed cfg}
    (path : WordHashWideMachine.Path rom (fun pc=>pc.val<count) n initial final)
    (outside : ∀ pc,pc.val<count → pc≠stop) (finished : final.pc=stop) (enough : n≤fuel.val)
    {memory : Memory cfg} (h : Rep cfg memory initial) (loaded : WordHashCommonRun.ProgramLoaded cfg memory rom count)
    (hs : memory (controlAddress cfg 1)=control cfg stop)
    (hf : memory (controlAddress cfg 2)=control cfg fuel)
    (address : Word (width cfg)) (extra : past cfg≤address.val) :
    WordHashCommonRun.run cfg memory address=memory address := by
  induction path generalizing fuel memory with
  | nil state =>
    have done : memory (controlAddress cfg 0)=memory (controlAddress cfg 1) := by rw [h.pc,hs,finished]
    rw [WordHashCommonRun.run,ite_eq_left done]
  | @cons n state final here tail ih =>
    have notdone : memory (controlAddress cfg 0)≠memory (controlAddress cfg 1) := by
      rw [h.pc,hs]
      intro same
      exact outside state.pc here (WordHashCommonWord.embed_injective _ same)
    have nonzero : (memory (controlAddress cfg 2)).val≠0 := by
      rw [hf]
      change fuel.val≠0
      omega
    have cell:=loaded state.pc here
    have active : state.pc.val<cfg.length := Nat.lt_of_lt_of_le here fits
    have hr:=WordHashCommonStep.step_correct h active rom cell
    have hg:=WordHashCommonRun.program_transport fits (WordHashCommonPersistence.step_code h active (rom state.pc) cell) loaded
    have nextRep : Rep cfg (WordHashCommonRun.advance cfg memory) (WordHashWideMachine.step rom state) :=
      WordHashCommonRun.write_control_rep hr 2 (by decide) (by decide) _
    have nextLoaded : WordHashCommonRun.ProgramLoaded cfg (WordHashCommonRun.advance cfg memory) rom count :=
      WordHashCommonRun.program_transport fits (WordHashCommonRun.write_control_code cfg (WordHashCommonCode.step cfg memory) 2 (by decide) _) hg
    have nextStop : WordHashCommonRun.advance cfg memory (controlAddress cfg 1)=control cfg stop := by
      rw [WordHashCommonRun.advance,WordHashCommonRAM.write_other (layout:=cfg) _ _ _ _
        (WordHashCommonPersistence.control_ne cfg 1 2 (by decide) (by decide) (by decide)),
        WordHashCommonPersistence.step_control h active (rom state.pc) cell 1 (by decide) (by decide),hs]
    have nextFuel : WordHashCommonRun.advance cfg memory (controlAddress cfg 2)=control cfg (word cfg.addressWidth (fuel.val-1)) := by
      rw [WordHashCommonRun.advance,WordHashCommonRAM.write_same,hf,WordHashCommonRun.control_decrement]
    have hv : (word cfg.addressWidth (fuel.val-1)).val=fuel.val-1 :=
      WordHashLookupPacket.word_value _ _ (by have h:=fuel.isLt;omega)
    rw [WordHashCommonRun.run,ite_eq_right notdone,ite_eq_right nonzero]
    exact (ih _ finished (by rw [hv];omega) nextRep nextLoaded nextStop nextFuel).trans
      (advance_extra h active (rom state.pc) cell address extra)

end DynamicLexBFS.WordHashCommonROMSourceFrame
