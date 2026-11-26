module
public import WordHashCommonPersistence

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonRun
open WordHashLookupPacket (Word word word_value)
open WordHashCommonLayout (Layout width controlAddress)
open WordHashCommonRAM (Memory Typed Rep write control)
open WordHashCommonCode (Loaded step)
open WordHashCommonPersistence (CodeEq)

def ProgramLoaded (layout : Layout) (memory : Memory layout)
    (rom : WordHashWideMachine.ROM layout.dataWidth layout.addressWidth) (count : Nat) : Prop :=
  ∀ pc,pc.val<count → Loaded layout memory pc.val (rom pc)

theorem image_pointwise (layout : Layout) (memory : Memory layout)
    (rom : WordHashWideMachine.ROM layout.dataWidth layout.addressWidth)
    (start : Nat) (cells : List (WordHashCommonImage.Cell layout))
    (shared : WordHashCommonImage.ImageLoaded layout memory start cells)
    (typed : WordHashWideMachine.Loaded rom start cells) (pc : Word layout.addressWidth)
    (low : start≤pc.val) (high : pc.val<start+cells.length) : Loaded layout memory pc.val (rom pc) := by
  induction cells generalizing start with
  | nil => simp only [List.length_nil,Nat.add_zero] at high;omega
  | cons cell rest ih =>
    obtain ⟨head,tail⟩:=shared
    obtain ⟨ht,tt⟩:=typed
    by_cases same : pc.val=start
    · have hw : word layout.addressWidth start=pc := by
        apply Fin.ext
        rw [word_value _ _ (by rw [←same];exact pc.isLt),same]
      rw [hw] at ht
      rw [ht,same]
      exact head
    · exact ih (start+1) tail tt (by omega) (by simp only [List.length_cons] at high;omega)

theorem image_program (layout : Layout) (memory : Memory layout)
    (rom : WordHashWideMachine.ROM layout.dataWidth layout.addressWidth)
    (cells : List (WordHashCommonImage.Cell layout))
    (shared : WordHashCommonImage.ImageLoaded layout memory 0 cells)
    (typed : WordHashWideMachine.Loaded rom 0 cells) : ProgramLoaded layout memory rom cells.length := by
  intro pc active
  exact image_pointwise layout memory rom 0 cells shared typed pc (Nat.zero_le _) (by rw [Nat.zero_add];exact active)

theorem program_transport {layout : Layout} {before after : Memory layout}
    {rom : WordHashWideMachine.ROM layout.dataWidth layout.addressWidth} {count : Nat}
    (fits : count≤layout.length) (same : CodeEq layout before after) (loaded : ProgramLoaded layout before rom count) : ProgramLoaded layout after rom count := by
  intro pc active
  exact WordHashCommonPersistence.loaded_transport same pc.val (rom pc) (Nat.lt_of_lt_of_le active fits) (loaded pc active)

theorem write_control_rep {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (index : Nat) (hi : index<4) (nonzero : index≠0) (value : Word (width layout)) :
    Rep layout (write memory (controlAddress layout index) value) state := by
  have ht:=WordHashCommonLayout.control_within layout index hi
  constructor
  · intro address
    rw [WordHashCommonRAM.write_other _ _ _ _ (WordHashCommonRAM.region_ne layout (by decide) _ _ (WordHashCommonRAM.data_within _ _) ht)]
    exact h.heap address
  · intro location
    rw [WordHashCommonRAM.write_other _ _ _ _ (WordHashCommonRAM.region_ne layout (by decide) _ _ (WordHashCommonLayout.register_within _ _) ht)]
    exact h.registers location
  · intro slot
    rw [WordHashCommonRAM.write_other _ _ _ _ (WordHashCommonRAM.region_ne layout (by decide) _ _ (WordHashCommonLayout.scratch_within _ _) ht)]
    exact h.scratch slot
  · rw [WordHashCommonRAM.write_other _ _ _ _ (WordHashCommonPersistence.control_ne layout 0 index (by decide) hi (Ne.symm nonzero))]
    exact h.pc

theorem write_control_code (layout : Layout) (memory : Memory layout) (index : Nat) (hi : index<4)
    (value : Word (width layout)) : CodeEq layout memory (write memory (controlAddress layout index) value) := by
  intro target ht
  exact WordHashCommonRAM.write_other _ _ _ _ (WordHashCommonRAM.region_ne layout (by decide) _ _ ht (WordHashCommonLayout.control_within _ _ hi))

-- Stop and fuel occupy common-word control cells 1 and 2. Each iteration
-- fetches and executes the installed instruction, then decrements stored fuel.
def advance (layout : Layout) (memory : Memory layout) : Memory layout :=
  write (step layout memory) (controlAddress layout 2)
    (WordHashCommonWord.subtract (memory (controlAddress layout 2)) (word (width layout) 1))

theorem advance_fuel (layout : Layout) (memory : Memory layout) :
    (advance layout memory (controlAddress layout 2)).val=(memory (controlAddress layout 2)).val-1 := by
  rw [advance,WordHashCommonRAM.write_same,WordHashCommonWord.subtract_eq,WordHashCommonCode.small_value layout 1 (by decide)]
  exact word_value _ _ (by have h:=(memory (controlAddress layout 2)).isLt;omega)

def run (layout : Layout) (memory : Memory layout) : Memory layout :=
  if memory (controlAddress layout 0)=memory (controlAddress layout 1) then memory
  else if (memory (controlAddress layout 2)).val=0 then memory
  else run layout (advance layout memory)
termination_by (memory (controlAddress layout 2)).val
decreasing_by
  rw [advance_fuel]
  omega

theorem control_decrement (layout : Layout) (fuel : Word layout.addressWidth) :
    WordHashCommonWord.subtract (control layout fuel) (word (width layout) 1)=
      control layout (word layout.addressWidth (fuel.val-1)) := by
  rw [WordHashCommonWord.subtract_eq,WordHashCommonCode.small_value layout 1 (by decide)]
  have hb : fuel.val-1<2^layout.addressWidth := by have h:=fuel.isLt;omega
  have he:=WordHashCommonWord.embed_word (WordHashCommonLayout.control_width layout) (word layout.addressWidth (fuel.val-1))
  rw [word_value _ _ hb] at he
  exact he.symm

theorem run_path {layout : Layout} (rom : WordHashWideMachine.ROM layout.dataWidth layout.addressWidth)
    (count : Nat) (fits : count≤layout.length) (stop fuel : Word layout.addressWidth) {n : Nat} {initial final : Typed layout}
    (path : WordHashWideMachine.Path rom (fun pc=>pc.val<count) n initial final)
    (outside : ∀ pc,pc.val<count → pc≠stop) (finished : final.pc=stop) (enough : n≤fuel.val)
    {memory : Memory layout} (h : Rep layout memory initial) (loaded : ProgramLoaded layout memory rom count)
    (hs : memory (controlAddress layout 1)=control layout stop)
    (hf : memory (controlAddress layout 2)=control layout fuel) : Rep layout (run layout memory) final := by
  induction path generalizing fuel memory with
  | nil state =>
    have done : memory (controlAddress layout 0)=memory (controlAddress layout 1) := by rw [h.pc,hs,finished]
    rw [run,ite_eq_left done]
    exact h
  | @cons n state final here tail ih =>
    have notdone : memory (controlAddress layout 0)≠memory (controlAddress layout 1) := by
      rw [h.pc,hs]
      intro same
      exact outside state.pc here (WordHashCommonWord.embed_injective _ same)
    have nonzero : (memory (controlAddress layout 2)).val≠0 := by
      rw [hf]
      change fuel.val≠0
      omega
    have cell:=loaded state.pc here
    have active : state.pc.val<layout.length := Nat.lt_of_lt_of_le here fits
    have hr:=WordHashCommonStep.step_correct h active rom cell
    have hg:=program_transport fits (WordHashCommonPersistence.step_code h active (rom state.pc) cell) loaded
    have nextRep : Rep layout (advance layout memory) (WordHashWideMachine.step rom state) :=
      write_control_rep hr 2 (by decide) (by decide) _
    have nextLoaded : ProgramLoaded layout (advance layout memory) rom count :=
      program_transport fits (write_control_code layout (step layout memory) 2 (by decide) _) hg
    have nextStop : advance layout memory (controlAddress layout 1)=control layout stop := by
      rw [advance,WordHashCommonRAM.write_other _ _ _ _ (WordHashCommonPersistence.control_ne layout 1 2 (by decide) (by decide) (by decide)),
        WordHashCommonPersistence.step_control h active (rom state.pc) cell 1 (by decide) (by decide),hs]
    have nextFuel : advance layout memory (controlAddress layout 2)=control layout (word layout.addressWidth (fuel.val-1)) := by
      rw [advance,WordHashCommonRAM.write_same,hf,control_decrement]
    have hv : (word layout.addressWidth (fuel.val-1)).val=fuel.val-1 := word_value _ _ (by have h:=fuel.isLt;omega)
    rw [run,ite_eq_right notdone,ite_eq_right nonzero]
    exact ih _ finished (by rw [hv];omega) nextRep nextLoaded nextStop nextFuel

end DynamicLexBFS.WordHashCommonRun
