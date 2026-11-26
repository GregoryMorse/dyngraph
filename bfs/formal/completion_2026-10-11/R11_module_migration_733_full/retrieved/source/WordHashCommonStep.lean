module
public import WordHashCommonCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonStep
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout controlAddress registerAddress)
open WordHashCommonRAM (Memory Typed Rep data control scratch write)
open WordHashCommonCode (Loaded step fetch_read encode pack small_value bitAnd)

theorem literal_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (destination : Nat) (value : Word layout.dataWidth) (next : Word layout.addressWidth)
    (loaded : Loaded layout memory state.pc.val (.expression (.literal destination value) next)) :
    Rep layout (step layout memory) (WordHashWideMachine.step (fun _=>.expression (.literal destination value) next) state) := by
  have ht:=(fetch_read h active 0 (by decide)).trans loaded.tag
  have ha:=(fetch_read h active 1 (by decide)).trans loaded.a
  have hb:=(fetch_read h active 2 (by decide)).trans loaded.b
  have hn:=(fetch_read h active 5 (by decide)).trans loaded.next
  have hs : step layout memory=write (write memory (scratch layout destination) (data layout value)) (controlAddress layout 0) (control layout next) := by
    simp only [step,ht,ha,hb,hn,encode,pack,small_value layout 1 (by decide)]
    rfl
  rw [hs]
  exact WordHashCommonRAM.write_pc (WordHashCommonRAM.write_scratch h destination value) next

theorem register_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (destination : Nat) (location : WordHashCallerIR.Location) (next : Word layout.addressWidth)
    (loaded : Loaded layout memory state.pc.val (.expression (.register destination location) next)) :
    Rep layout (step layout memory) (WordHashWideMachine.step (fun _=>.expression (.register destination location) next) state) := by
  have ht:=(fetch_read h active 0 (by decide)).trans loaded.tag
  have ha:=(fetch_read h active 1 (by decide)).trans loaded.a
  have hb:=(fetch_read h active 2 (by decide)).trans loaded.b
  have hn:=(fetch_read h active 5 (by decide)).trans loaded.next
  have hs : step layout memory=write (write memory (scratch layout destination) (data layout (state.core.store.registers location))) (controlAddress layout 0) (control layout next) := by
    simp only [step,ht,ha,hb,hn,encode,pack,small_value layout 2 (by decide),h.registers]
    rfl
  rw [hs]
  exact WordHashCommonRAM.write_pc (WordHashCommonRAM.write_scratch h destination (state.core.store.registers location)) next

theorem assign_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (location : WordHashCallerIR.Location) (next : Word layout.addressWidth)
    (loaded : Loaded layout memory state.pc.val (.assign location next)) :
    Rep layout (step layout memory) (WordHashWideMachine.step (fun _=>.assign location next) state) := by
  have ht:=(fetch_read h active 0 (by decide)).trans loaded.tag
  have ha:=(fetch_read h active 1 (by decide)).trans loaded.a
  have hb:=(fetch_read h active 2 (by decide)).trans loaded.b
  have hn:=(fetch_read h active 5 (by decide)).trans loaded.next
  have hv:=WordHashCommonRAM.read_scratch h 0
  have hs : step layout memory=write (write memory (registerAddress layout location) (data layout (WordHashExpressionRegisters.read state.core.scratch 0))) (controlAddress layout 0) (control layout next) := by
    simp only [step,ht,ha,hb,hn,encode,pack,small_value layout 7 (by decide),hv]
    rfl
  rw [hs]
  exact WordHashCommonRAM.write_pc (WordHashCommonRAM.write_register h location (WordHashExpressionRegisters.read state.core.scratch 0)) next

theorem load_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (destination address : Nat) (next : Word layout.addressWidth)
    (loaded : Loaded layout memory state.pc.val (.expression (.load destination address) next)) :
    Rep layout (step layout memory) (WordHashWideMachine.step (fun _=>.expression (.load destination address) next) state) := by
  have ht:=(fetch_read h active 0 (by decide)).trans loaded.tag
  have ha:=(fetch_read h active 1 (by decide)).trans loaded.a
  have hb:=(fetch_read h active 2 (by decide)).trans loaded.b
  have hn:=(fetch_read h active 5 (by decide)).trans loaded.next
  have hv:=WordHashCommonRAM.read_scratch h address
  have hs : step layout memory=write (write memory (scratch layout destination)
      (data layout (state.core.store.heap (WordHashExpressionRegisters.read state.core.scratch address)))) (controlAddress layout 0) (control layout next) := by
    simp only [step,ht,ha,hb,hn,encode,pack,small_value layout 6 (by decide),hv,h.heap]
    rfl
  rw [hs]
  exact WordHashCommonRAM.write_pc (WordHashCommonRAM.write_scratch h destination
    (state.core.store.heap (WordHashExpressionRegisters.read state.core.scratch address))) next

theorem store_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (next : Word layout.addressWidth)
    (loaded : Loaded layout memory state.pc.val (.store next)) :
    Rep layout (step layout memory) (WordHashWideMachine.step (fun _=>.store next) state) := by
  have ht:=(fetch_read h active 0 (by decide)).trans loaded.tag
  have ha:=(fetch_read h active 1 (by decide)).trans loaded.a
  have hb:=(fetch_read h active 2 (by decide)).trans loaded.b
  have hn:=(fetch_read h active 5 (by decide)).trans loaded.next
  have h0:=WordHashCommonRAM.read_scratch h 0
  have h1:=WordHashCommonRAM.read_scratch h 1
  have hs : step layout memory=write (write memory (data layout (WordHashExpressionRegisters.read state.core.scratch 0))
      (data layout (WordHashExpressionRegisters.read state.core.scratch 1))) (controlAddress layout 0) (control layout next) := by
    simp only [step,ht,ha,hb,hn,encode,pack,small_value layout 8 (by decide),h0,h1]
    rfl
  rw [hs]
  exact WordHashCommonRAM.write_pc (WordHashCommonRAM.write_heap h
    (WordHashExpressionRegisters.read state.core.scratch 0) (WordHashExpressionRegisters.read state.core.scratch 1)) next

theorem add_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (destination left right : Nat) (next : Word layout.addressWidth)
    (loaded : Loaded layout memory state.pc.val (.expression (.binary .add destination left right) next)) :
    Rep layout (step layout memory) (WordHashWideMachine.step (fun _=>.expression (.binary .add destination left right) next) state) := by
  have ht:=(fetch_read h active 0 (by decide)).trans loaded.tag
  have ha:=(fetch_read h active 1 (by decide)).trans loaded.a
  have hb:=(fetch_read h active 2 (by decide)).trans loaded.b
  have hc:=(fetch_read h active 3 (by decide)).trans loaded.c
  have hd:=(fetch_read h active 4 (by decide)).trans loaded.d
  have hn:=(fetch_read h active 5 (by decide)).trans loaded.next
  have hl:=WordHashCommonRAM.read_scratch h left
  have hr:=WordHashCommonRAM.read_scratch h right
  let result:=WordHashExpressionRegisters.calculate .add (WordHashExpressionRegisters.read state.core.scratch left) (WordHashExpressionRegisters.read state.core.scratch right)
  have hv : bitAnd (WordHashCommonWord.add (data layout (WordHashExpressionRegisters.read state.core.scratch left))
      (data layout (WordHashExpressionRegisters.read state.core.scratch right))) (word _ (2^layout.dataWidth-1))=data layout result := by
    rw [WordHashCommonCode.bitAnd_mask]
    exact WordHashCommonWord.add_preserves (WordHashCommonLayout.data_width layout) _ _
  have hs : step layout memory=write (write memory (scratch layout destination) (data layout result)) (controlAddress layout 0) (control layout next) := by
    simp only [step,ht,ha,hb,hc,hd,hn,encode,pack,small_value layout 3 (by decide),hl,hr,hv]
    rfl
  rw [hs]
  exact WordHashCommonRAM.write_pc (WordHashCommonRAM.write_scratch h destination result) next

theorem subtract_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (destination left right : Nat) (next : Word layout.addressWidth)
    (loaded : Loaded layout memory state.pc.val (.expression (.binary .subtract destination left right) next)) :
    Rep layout (step layout memory) (WordHashWideMachine.step (fun _=>.expression (.binary .subtract destination left right) next) state) := by
  have ht:=(fetch_read h active 0 (by decide)).trans loaded.tag
  have ha:=(fetch_read h active 1 (by decide)).trans loaded.a
  have hb:=(fetch_read h active 2 (by decide)).trans loaded.b
  have hc:=(fetch_read h active 3 (by decide)).trans loaded.c
  have hd:=(fetch_read h active 4 (by decide)).trans loaded.d
  have hn:=(fetch_read h active 5 (by decide)).trans loaded.next
  have hl:=WordHashCommonRAM.read_scratch h left
  have hr:=WordHashCommonRAM.read_scratch h right
  let result:=WordHashExpressionRegisters.calculate .subtract (WordHashExpressionRegisters.read state.core.scratch left) (WordHashExpressionRegisters.read state.core.scratch right)
  have hv : bitAnd (WordHashCommonWord.subtract (data layout (WordHashExpressionRegisters.read state.core.scratch left))
      (data layout (WordHashExpressionRegisters.read state.core.scratch right))) (word _ (2^layout.dataWidth-1))=data layout result := by
    rw [WordHashCommonCode.bitAnd_mask]
    exact WordHashCommonWord.subtract_preserves (WordHashCommonLayout.data_width layout) _ _
  have hs : step layout memory=write (write memory (scratch layout destination) (data layout result)) (controlAddress layout 0) (control layout next) := by
    simp only [step,ht,ha,hb,hc,hd,hn,encode,pack,small_value layout 4 (by decide),hl,hr,hv]
    rfl
  rw [hs]
  exact WordHashCommonRAM.write_pc (WordHashCommonRAM.write_scratch h destination result) next

theorem multiply_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (destination left right : Nat) (next : Word layout.addressWidth)
    (loaded : Loaded layout memory state.pc.val (.expression (.binary .multiply destination left right) next)) :
    Rep layout (step layout memory) (WordHashWideMachine.step (fun _=>.expression (.binary .multiply destination left right) next) state) := by
  have ht:=(fetch_read h active 0 (by decide)).trans loaded.tag
  have ha:=(fetch_read h active 1 (by decide)).trans loaded.a
  have hb:=(fetch_read h active 2 (by decide)).trans loaded.b
  have hc:=(fetch_read h active 3 (by decide)).trans loaded.c
  have hd:=(fetch_read h active 4 (by decide)).trans loaded.d
  have hn:=(fetch_read h active 5 (by decide)).trans loaded.next
  have hl:=WordHashCommonRAM.read_scratch h left
  have hr:=WordHashCommonRAM.read_scratch h right
  let result:=WordHashExpressionRegisters.calculate .multiply (WordHashExpressionRegisters.read state.core.scratch left) (WordHashExpressionRegisters.read state.core.scratch right)
  have hv : bitAnd (WordHashCommonWord.multiply (data layout (WordHashExpressionRegisters.read state.core.scratch left))
      (data layout (WordHashExpressionRegisters.read state.core.scratch right))) (word _ (2^layout.dataWidth-1))=data layout result := by
    rw [WordHashCommonCode.bitAnd_mask]
    exact WordHashCommonWord.multiply_preserves (WordHashCommonLayout.data_width layout) _ _
  have hs : step layout memory=write (write memory (scratch layout destination) (data layout result)) (controlAddress layout 0) (control layout next) := by
    simp only [step,ht,ha,hb,hc,hd,hn,encode,pack,small_value layout 5 (by decide),hl,hr,hv]
    rfl
  rw [hs]
  exact WordHashCommonRAM.write_pc (WordHashCommonRAM.write_scratch h destination result) next

theorem equal_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (yes no : Word layout.addressWidth)
    (loaded : Loaded layout memory state.pc.val (.branch .equal yes no)) :
    Rep layout (step layout memory) (WordHashWideMachine.step (fun _=>.branch .equal yes no) state) := by
  have ht:=(fetch_read h active 0 (by decide)).trans loaded.tag
  have ha:=(fetch_read h active 1 (by decide)).trans loaded.a
  have hb:=(fetch_read h active 2 (by decide)).trans loaded.b
  have hc:=(fetch_read h active 3 (by decide)).trans loaded.c
  have hd:=(fetch_read h active 4 (by decide)).trans loaded.d
  have h0:=WordHashCommonRAM.read_scratch h 0
  have h1:=WordHashCommonRAM.read_scratch h 1
  have hs : step layout memory=write memory (controlAddress layout 0)
      (if (WordHashExpressionRegisters.read state.core.scratch 0).val=(WordHashExpressionRegisters.read state.core.scratch 1).val
       then control layout yes else control layout no) := by
    simp only [step,ht,ha,hb,hc,hd,encode,pack,small_value layout 10 (by decide),h0,h1,data,WordHashCommonWord.embed_value]
    rfl
  rw [hs]
  by_cases same : (WordHashExpressionRegisters.read state.core.scratch 0).val=(WordHashExpressionRegisters.read state.core.scratch 1).val
  · simpa [WordHashWideMachine.step,WordHashCompiledBody.checked,WordHashCompiledBody.compare,same] using WordHashCommonRAM.write_pc h yes
  · simpa [WordHashWideMachine.step,WordHashCompiledBody.checked,WordHashCompiledBody.compare,same] using WordHashCommonRAM.write_pc h no

theorem less_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (yes no : Word layout.addressWidth)
    (loaded : Loaded layout memory state.pc.val (.branch .less yes no)) :
    Rep layout (step layout memory) (WordHashWideMachine.step (fun _=>.branch .less yes no) state) := by
  have ht:=(fetch_read h active 0 (by decide)).trans loaded.tag
  have ha:=(fetch_read h active 1 (by decide)).trans loaded.a
  have hb:=(fetch_read h active 2 (by decide)).trans loaded.b
  have hc:=(fetch_read h active 3 (by decide)).trans loaded.c
  have hd:=(fetch_read h active 4 (by decide)).trans loaded.d
  have h0:=WordHashCommonRAM.read_scratch h 0
  have h1:=WordHashCommonRAM.read_scratch h 1
  have hs : step layout memory=write memory (controlAddress layout 0)
      (if (WordHashExpressionRegisters.read state.core.scratch 0).val<(WordHashExpressionRegisters.read state.core.scratch 1).val
       then control layout yes else control layout no) := by
    simp only [step,ht,ha,hb,hc,hd,encode,pack,small_value layout 11 (by decide),h0,h1,data,WordHashCommonWord.embed_value]
    rfl
  rw [hs]
  by_cases same : (WordHashExpressionRegisters.read state.core.scratch 0).val<(WordHashExpressionRegisters.read state.core.scratch 1).val
  · simpa [WordHashWideMachine.step,WordHashCompiledBody.checked,WordHashCompiledBody.compare,same] using WordHashCommonRAM.write_pc h yes
  · simpa [WordHashWideMachine.step,WordHashCompiledBody.checked,WordHashCompiledBody.compare,same] using WordHashCommonRAM.write_pc h no

theorem cell_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (cell : WordHashWideMachine.Cell layout.dataWidth layout.addressWidth)
    (loaded : Loaded layout memory state.pc.val cell) :
    Rep layout (step layout memory) (WordHashWideMachine.step (fun _=>cell) state) := by
  cases cell with
  | halt => exact WordHashCommonCode.halt_correct h active loaded
  | jump next => exact WordHashCommonCode.jump_correct h active next loaded
  | assign location next => exact assign_correct h active location next loaded
  | store next => exact store_correct h active next loaded
  | branch comparison yes no =>
    cases comparison with
    | equal => exact equal_correct h active yes no loaded
    | less => exact less_correct h active yes no loaded
  | expression instruction next =>
    cases instruction with
    | literal destination value => exact literal_correct h active destination value next loaded
    | register destination location => exact register_correct h active destination location next loaded
    | load destination address => exact load_correct h active destination address next loaded
    | binary operation destination left right =>
      cases operation with
      | add => exact add_correct h active destination left right next loaded
      | subtract => exact subtract_correct h active destination left right next loaded
      | multiply => exact multiply_correct h active destination left right next loaded

theorem step_correct {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (active : state.pc.val<layout.length) (rom : WordHashWideMachine.ROM layout.dataWidth layout.addressWidth)
    (loaded : Loaded layout memory state.pc.val (rom state.pc)) :
    Rep layout (step layout memory) (WordHashWideMachine.step rom state) := by
  have hs : WordHashWideMachine.step (fun _=>rom state.pc) state=WordHashWideMachine.step rom state := by
    simp only [WordHashWideMachine.step]
  rw [←hs]
  exact cell_correct h active (rom state.pc) loaded

end DynamicLexBFS.WordHashCommonStep
