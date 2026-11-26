module
public import WordHashCommonImage

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonPersistence
open WordHashLookupPacket (Word)
open WordHashCommonLayout (Layout width codeAddress controlAddress registerAddress Within)
open WordHashCommonRAM (Memory Typed Rep write data control scratch)
open WordHashCommonCode (Loaded step fetch_read encode pack small_value bitAnd)

-- A proof-side description of the writes; the executable interpreter is still
-- WordHashCommonCode.step and reads its instruction from the shared store.
def effect (layout : Layout) (memory : Memory layout) : WordHashCommonImage.Cell layout → Memory layout
  | .halt => memory
  | .expression instruction next =>
    let out:=match instruction with
      | .literal destination value => write memory (scratch layout destination) (data layout value)
      | .register destination location => write memory (scratch layout destination) (memory (registerAddress layout location))
      | .binary operation destination left right =>
        let l:=memory (scratch layout left)
        let r:=memory (scratch layout right)
        let result:=match operation with
          | .add => WordHashCommonWord.add l r
          | .subtract => WordHashCommonWord.subtract l r
          | .multiply => WordHashCommonWord.multiply l r
        write memory (scratch layout destination) (bitAnd result (WordHashLookupPacket.word _ (2^layout.dataWidth-1)))
      | .load destination address => write memory (scratch layout destination) (memory (memory (scratch layout address)))
    write out (controlAddress layout 0) (control layout next)
  | .assign location next => write (write memory (registerAddress layout location) (memory (scratch layout 0))) (controlAddress layout 0) (control layout next)
  | .store next => write (write memory (memory (scratch layout 0)) (memory (scratch layout 1))) (controlAddress layout 0) (control layout next)
  | .jump next => write memory (controlAddress layout 0) (control layout next)
  | .branch comparison yes no =>
    let test:=match comparison with
      | .equal => decide ((memory (scratch layout 0)).val=(memory (scratch layout 1)).val)
      | .less => decide ((memory (scratch layout 0)).val<(memory (scratch layout 1)).val)
    write memory (controlAddress layout 0) (if test then control layout yes else control layout no)

theorem step_effect {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (cell : WordHashCommonImage.Cell layout)
    (loaded : Loaded layout memory state.pc.val cell) : step layout memory=effect layout memory cell := by
  have ht:=(fetch_read h active 0 (by decide)).trans loaded.tag
  have ha:=(fetch_read h active 1 (by decide)).trans loaded.a
  have hb:=(fetch_read h active 2 (by decide)).trans loaded.b
  have hc:=(fetch_read h active 3 (by decide)).trans loaded.c
  have hd:=(fetch_read h active 4 (by decide)).trans loaded.d
  have hn:=(fetch_read h active 5 (by decide)).trans loaded.next
  cases cell with
  | expression instruction next =>
    cases instruction with
    | binary operation destination left right => cases operation <;> simp_all [step,encode,pack,effect,small_value]
    | literal | register | load => simp_all [step,encode,pack,effect,small_value]
  | branch comparison yes no => cases comparison <;> simp_all [step,encode,pack,effect,small_value]
  | halt | jump | assign | store => simp_all [step,encode,pack,effect,small_value]

def CodeEq (layout : Layout) (before after : Memory layout) : Prop :=
  ∀ target,Within layout .code target → after target=before target

theorem step_readonly {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (cell : WordHashCommonImage.Cell layout)
    (loaded : Loaded layout memory state.pc.val cell) (target : Word (width layout))
    (np : target≠controlAddress layout 0) (ns : ∀ index,target≠scratch layout index)
    (nr : ∀ location,target≠registerAddress layout location) (nh : ∀ address,target≠data layout address) :
    step layout memory target=memory target := by
  have hp : ∀ (m : Memory layout) value,write m (controlAddress layout 0) value target=m target := by
    intro m value
    exact WordHashCommonRAM.write_other _ _ _ _ np
  have hs : ∀ (m : Memory layout) index value,write m (scratch layout index) value target=m target := by
    intro m index value
    exact WordHashCommonRAM.write_other _ _ _ _ (ns index)
  have hr : ∀ (m : Memory layout) location value,write m (registerAddress layout location) value target=m target := by
    intro m location value
    exact WordHashCommonRAM.write_other _ _ _ _ (nr location)
  have hh : ∀ (m : Memory layout) address value,write m (data layout address) value target=m target := by
    intro m address value
    exact WordHashCommonRAM.write_other _ _ _ _ (nh address)
  have h0:=WordHashCommonRAM.read_scratch h 0
  rw [step_effect h active cell loaded]
  cases cell with
  | expression instruction next =>
    cases instruction with
    | binary operation destination left right => cases operation <;> simp_all [effect]
    | literal | register | load => simp_all [effect]
  | branch comparison yes no => cases comparison <;> simp_all [effect]
  | halt | jump | assign | store => simp_all [effect]

theorem step_code {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (cell : WordHashCommonImage.Cell layout)
    (loaded : Loaded layout memory state.pc.val cell) : CodeEq layout memory (step layout memory) := by
  intro target ht
  apply step_readonly h active cell loaded target
  · exact WordHashCommonRAM.region_ne layout (by decide) _ _ ht (WordHashCommonLayout.control_within _ _ (by decide))
  · intro index
    exact WordHashCommonRAM.region_ne layout (by decide) _ _ ht (WordHashCommonLayout.scratch_within _ _)
  · intro location
    exact WordHashCommonRAM.region_ne layout (by decide) _ _ ht (WordHashCommonLayout.register_within _ _)
  · intro address
    exact WordHashCommonRAM.region_ne layout (by decide) _ _ ht (WordHashCommonRAM.data_within _ _)

theorem control_ne (layout : Layout) (left right : Nat) (hl : left<4) (hr : right<4) (different : left≠right) :
    controlAddress layout left≠controlAddress layout right := by
  intro he
  have hv:=congrArg (fun value : Word (width layout)=>value.val) he
  rw [WordHashCommonLayout.control_value layout left hl,WordHashCommonLayout.control_value layout right hr] at hv
  omega

theorem step_control {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (cell : WordHashCommonImage.Cell layout)
    (loaded : Loaded layout memory state.pc.val cell) (index : Nat) (hi : index<4) (nonzero : index≠0) :
    step layout memory (controlAddress layout index)=memory (controlAddress layout index) := by
  have ht:=WordHashCommonLayout.control_within layout index hi
  apply step_readonly h active cell loaded (controlAddress layout index)
  · exact control_ne layout index 0 hi (by decide) nonzero
  · intro slot
    exact WordHashCommonRAM.region_ne layout (by decide) _ _ ht (WordHashCommonLayout.scratch_within _ _)
  · intro location
    exact WordHashCommonRAM.region_ne layout (by decide) _ _ ht (WordHashCommonLayout.register_within _ _)
  · intro address
    exact WordHashCommonRAM.region_ne layout (by decide) _ _ ht (WordHashCommonRAM.data_within _ _)

theorem loaded_transport {layout : Layout} {before after : Memory layout} (same : CodeEq layout before after)
    (pc : Nat) (cell : WordHashCommonImage.Cell layout) (hp : pc<layout.length) (loaded : Loaded layout before pc cell) :
    Loaded layout after pc cell := by
  constructor
  · exact (same _ (WordHashCommonLayout.code_within _ _ _ hp (by decide))).trans loaded.tag
  · exact (same _ (WordHashCommonLayout.code_within _ _ _ hp (by decide))).trans loaded.a
  · exact (same _ (WordHashCommonLayout.code_within _ _ _ hp (by decide))).trans loaded.b
  · exact (same _ (WordHashCommonLayout.code_within _ _ _ hp (by decide))).trans loaded.c
  · exact (same _ (WordHashCommonLayout.code_within _ _ _ hp (by decide))).trans loaded.d
  · exact (same _ (WordHashCommonLayout.code_within _ _ _ hp (by decide))).trans loaded.next

end DynamicLexBFS.WordHashCommonPersistence
