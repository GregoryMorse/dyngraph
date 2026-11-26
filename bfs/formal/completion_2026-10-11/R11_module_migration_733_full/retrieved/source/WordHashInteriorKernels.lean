module
public import WordHashInteriorUnlink

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorKernels
open WordHashLookupPacket
open WordHashFlatCaller (Store)
open WordHashInteriorStore (machine context)

def unlinkPrepared {width : Nat} (state : Store width) : Store width :=
  let seeded:=WordHashInteriorStore.run WordHashWordUnlinkBound.setupCode state
  WordHashFlatCaller.write seeded (.argument .initialized)
    (WordHashInteriorStore.evaluate (.add (.metadata .live) (.literal 1)) seeded)

theorem unlink_prepared_machine {width : Nat} (state : Store width) :
    machine (unlinkPrepared state)=WordHashErasedWordProgram.run (context state) WordHashWordUnlinkBound.setupCode (machine state) := by
  rw [unlinkPrepared,WordHashInteriorStore.machine_write_argument,WordHashInteriorStore.machine_run]

theorem unlink_prepared_context {width : Nat} (state : Store width) : context (unlinkPrepared state)=context state := by
  rw [unlinkPrepared,WordHashInteriorStore.context_write_argument,WordHashInteriorStore.context_run]

theorem unlink_prepared_fuel {width : Nat} (state : Store width) :
    WordHashInteriorLookup.fuel (unlinkPrepared state)=WordHashErasedWordProgram.evaluate (context state)
      (WordHashErasedWordProgram.run (context state) WordHashWordUnlinkBound.setupCode (machine state))
      (.add (.metadata .live) (.literal 1)) := by
  change WordHashInteriorStore.evaluate (.add (.metadata .live) (.literal 1))
    (WordHashInteriorStore.run WordHashWordUnlinkBound.setupCode state)=_
  rw [WordHashInteriorStore.evaluate_refinement,WordHashInteriorStore.context_run,WordHashInteriorStore.machine_run]

def headInputs {width : Nat} (bucket : Word width) (state : Store width) : Store width :=
  let cursor:=state.registers (.packet false .cursor)
  let s0:=WordHashFlatCaller.write state (.packet false .query) bucket
  let s1:=WordHashFlatCaller.write s0 (.packet false .value) cursor
  WordHashFlatCaller.write s1 (.packet false .fuel) (state.registers (.context .live))

theorem head_inputs_machine {width : Nat} (bucket : Word width) (state : Store width) :
    machine (headInputs bucket state)=WordHashWordUnlinkBound.headInputs (context state) bucket (machine state) := rfl

theorem head_inputs_context {width : Nat} (bucket : Word width) (state : Store width) :
    context (headInputs bucket state)=context state := rfl

def rootFrame {width : Nat} (state : Store width) : WordHashInteriorUnlink.Saved width :=
  ⟨state.registers (.packet false .query),word width 0,word width 0,word width 0⟩

-- Retain the actual pre-search bucket as a saved root word, then pop that
-- returned stack frame. No old Machine or heap is retained across unlink.
def unlinkChain {width : Nat} (state : Store width) : Store width :=
  let tail:=WordHashInteriorUnlink.unlink [rootFrame state] (unlinkPrepared state)
  match tail.2 with
  | [] => tail.1
  | saved::_ => WordHashInteriorStore.run WordHashWordHeadWrite.writeHeadCode (headInputs saved.address tail.1)

theorem unlink_chain_machine {width : Nat} (state : Store width) :
    machine (unlinkChain state)=WordHashErasedKernels.unlinkChain (context state) (machine state) := by
  have h:=WordHashInteriorUnlink.unlink_refinement [rootFrame state] (unlinkPrepared state)
  have hm:=congrArg Prod.fst h
  have hc:=congrArg (fun out=>out.2.1) h
  have hs:=congrArg (fun out=>out.2.2) h
  simp only [WordHashInteriorUnlink.observe] at hm hc hs
  simp only [unlink_prepared_machine,unlink_prepared_context,unlink_prepared_fuel] at hm hc
  unfold unlinkChain
  dsimp only
  rw [hs]
  simp only [WordHashInteriorStore.machine_run,head_inputs_machine,head_inputs_context,hm,hc]
  rfl

theorem unlink_chain_context {width : Nat} (state : Store width) : context (unlinkChain state)=context state := by
  have h:=WordHashInteriorUnlink.unlink_refinement [rootFrame state] (unlinkPrepared state)
  have hc:=congrArg (fun out=>out.2.1) h
  have hs:=congrArg (fun out=>out.2.2) h
  simp only [WordHashInteriorUnlink.observe] at hc hs
  rw [unlink_prepared_context] at hc
  unfold unlinkChain
  dsimp only
  rw [hs]
  rw [WordHashInteriorStore.context_run,head_inputs_context,hc]

theorem query_saved_packet {width : Nat} (state : Store width) :
    (WordHashFlatCaller.decode (WordHashInteriorLookup.query state)).savedPacket=
      (WordHashFlatCaller.decode state).savedPacket := by
  have h : ∀ reg,(WordHashInteriorLookup.query state).registers (.packet true reg)=state.registers (.packet true reg) := by
    intro reg
    exact WordHashInteriorLookup.query_other state (.packet true reg) (by intro bad;cases bad)
      (by intro other bad;cases bad)
  change WordHashCallerLayout.packetView (WordHashInteriorLookup.query state).registers true=
    WordHashCallerLayout.packetView state.registers true
  simp only [WordHashCallerLayout.packetView,h]

theorem save_packet {width : Nat} (state : Store width) :
    (WordHashFlatCaller.decode (WordHashFlatCaller.run WordHashCallerIR.saveCode state)).savedPacket=(machine state).packet := by
  have h:=congrArg WordHashCallerIR.State.savedPacket (WordHashFlatCaller.run_refinement WordHashCallerIR.saveCode state)
  rw [WordHashCallerIR.save_output] at h
  exact h

theorem save_heap {width : Nat} (state : Store width) :
    (WordHashFlatCaller.run WordHashCallerIR.saveCode state).heap=state.heap := by
  have h:=congrArg (fun out=>out.active.heap) (WordHashFlatCaller.run_refinement WordHashCallerIR.saveCode state)
  rw [WordHashCallerIR.save_output] at h
  exact h

theorem restore_machine {width : Nat} (state : Store width) :
    machine (WordHashFlatCaller.run WordHashCallerIR.restoreCode state)=
      ⟨(WordHashFlatCaller.decode state).savedPacket,state.heap⟩ := by
  have h:=congrArg (fun out=>WordHashInteriorLanguage.machine out.active)
    (WordHashFlatCaller.run_refinement WordHashCallerIR.restoreCode state)
  rw [WordHashCallerIR.restore_output] at h
  exact h

def backedQuery {width : Nat} (state : Store width) : Store width :=
  WordHashInteriorLookup.query (WordHashFlatCaller.run WordHashCallerIR.saveCode state)

def restoredQuery {width : Nat} (state : Store width) : Store width :=
  WordHashFlatCaller.run WordHashCallerIR.restoreCode (backedQuery state)

theorem restored_query_machine {width : Nat} (state : Store width) :
    machine (restoredQuery state)=machine state := by
  unfold restoredQuery backedQuery
  rw [restore_machine,query_saved_packet,save_packet,WordHashInteriorLookup.query_heap,save_heap]
  rfl

theorem query_replacement {width : Nat} (state : Store width) :
    (WordHashInteriorLookup.query state).registers (.argument .live)=state.registers (.argument .live) :=
  WordHashInteriorLookup.query_other state (.argument .live) (by decide) (by intro reg bad;cases bad)

def overwriteInputs {width : Nat} (state : Store width) : Store width :=
  WordHashFlatCaller.write state (.packet false .query) (state.registers (.argument .live))

theorem overwrite_inputs_machine {width : Nat} (state : Store width) :
    machine (overwriteInputs state)=WordHashWordOverwrite.install (state.registers (.argument .live)) (machine state) := rfl

theorem overwrite_inputs_context {width : Nat} (state : Store width) :
    context (overwriteInputs state)=context state := rfl

def overwrite {width : Nat} (state : Store width) : Store width :=
  let searched:=WordHashInteriorLookup.query state
  WordHashInteriorStore.run WordHashWordOverwrite.suffixCode (overwriteInputs searched)

theorem overwrite_machine {width : Nat} (state : Store width) :
    machine (overwrite state)=(WordHashErasedKernels.overwrite (context state)
      (state.registers (.argument .live)) (machine state)).1 := by
  unfold overwrite
  dsimp only
  rw [WordHashInteriorStore.machine_run,overwrite_inputs_machine,overwrite_inputs_context,query_replacement,
    (WordHashInteriorLookup.query_refinement state).1,(WordHashInteriorLookup.query_refinement state).2.2]
  rfl

theorem save_machine {width : Nat} (state : Store width) :
    machine (WordHashFlatCaller.run WordHashCallerIR.saveCode state)=machine state := by
  have h:=congrArg (fun out=>WordHashInteriorLanguage.machine out.active)
    (WordHashFlatCaller.run_refinement WordHashCallerIR.saveCode state)
  rw [WordHashCallerIR.save_output] at h
  exact h

theorem save_context {width : Nat} (state : Store width) :
    context (WordHashFlatCaller.run WordHashCallerIR.saveCode state)=context state := by
  have h:=congrArg (fun out=>out.active.context) (WordHashFlatCaller.run_refinement WordHashCallerIR.saveCode state)
  rw [WordHashCallerIR.save_output] at h
  exact h

theorem restore_context {width : Nat} (state : Store width) :
    context (WordHashFlatCaller.run WordHashCallerIR.restoreCode state)=context state := by
  have h:=congrArg (fun out=>out.active.context) (WordHashFlatCaller.run_refinement WordHashCallerIR.restoreCode state)
  rw [WordHashCallerIR.restore_output] at h
  exact h

theorem save_argument {width : Nat} (state : Store width) (field : WordHashWordProgram.Meta) :
    (WordHashFlatCaller.run WordHashCallerIR.saveCode state).registers (.argument field)=state.registers (.argument field) := by
  rw [←WordHashCallerLayout.get_decode (WordHashFlatCaller.run WordHashCallerIR.saveCode state).registers
    (WordHashFlatCaller.run WordHashCallerIR.saveCode state).heap (.argument field),
    ←WordHashCallerLayout.get_decode state.registers state.heap (.argument field)]
  change WordHashCallerIR.get (WordHashFlatCaller.decode (WordHashFlatCaller.run WordHashCallerIR.saveCode state)) (.argument field)=_
  rw [WordHashFlatCaller.run_refinement,WordHashCallerIR.save_output]
  rfl

theorem restore_argument {width : Nat} (state : Store width) (field : WordHashWordProgram.Meta) :
    (WordHashFlatCaller.run WordHashCallerIR.restoreCode state).registers (.argument field)=state.registers (.argument field) := by
  rw [←WordHashCallerLayout.get_decode (WordHashFlatCaller.run WordHashCallerIR.restoreCode state).registers
    (WordHashFlatCaller.run WordHashCallerIR.restoreCode state).heap (.argument field),
    ←WordHashCallerLayout.get_decode state.registers state.heap (.argument field)]
  change WordHashCallerIR.get (WordHashFlatCaller.decode (WordHashFlatCaller.run WordHashCallerIR.restoreCode state)) (.argument field)=_
  rw [WordHashFlatCaller.run_refinement,WordHashCallerIR.restore_output]
  rfl

theorem word_argument {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) (field : WordHashWordProgram.Meta) :
    (WordHashInteriorStore.run code state).registers (.argument field)=state.registers (.argument field) :=
  WordHashInteriorStore.other_registers code state (.argument field) (by intro reg bad;cases bad)

theorem backed_query_machine {width : Nat} (state : Store width) :
    machine (backedQuery state)=(WordHashErasedKernels.query (context state) (machine state)).1 := by
  unfold backedQuery
  rw [(WordHashInteriorLookup.query_refinement _).1,save_context,save_machine]

theorem backed_query_context {width : Nat} (state : Store width) : context (backedQuery state)=context state := by
  unfold backedQuery
  rw [(WordHashInteriorLookup.query_refinement _).2.2,save_context]

theorem backed_query_fuel {width : Nat} (state : Store width) :
    WordHashInteriorLookup.fuel (backedQuery state)=(WordHashErasedKernels.query (context state) (machine state)).2 := by
  unfold backedQuery
  rw [(WordHashInteriorLookup.query_refinement _).2.1,save_context,save_machine]

theorem restore_backed_machine {width : Nat} (state : Store width) :
    machine (WordHashFlatCaller.run WordHashCallerIR.restoreCode (backedQuery state))=machine state :=
  restored_query_machine state

theorem restore_backed_context {width : Nat} (state : Store width) :
    context (WordHashFlatCaller.run WordHashCallerIR.restoreCode (backedQuery state))=context state := by
  rw [restore_context,backed_query_context]

theorem restore_backed_replacement {width : Nat} (state : Store width) :
    (WordHashFlatCaller.run WordHashCallerIR.restoreCode (backedQuery state)).registers (.argument .live)=state.registers (.argument .live) := by
  rw [restore_argument,backedQuery,query_replacement,save_argument]

theorem overwrite_context {width : Nat} (state : Store width) : context (overwrite state)=context state := by
  unfold overwrite
  dsimp only
  rw [WordHashInteriorStore.context_run,overwrite_inputs_context,(WordHashInteriorLookup.query_refinement state).2.2]

theorem overwrite_fuel {width : Nat} (state : Store width) :
    WordHashInteriorLookup.fuel (overwrite state)=(WordHashErasedKernels.overwrite (context state)
      (state.registers (.argument .live)) (machine state)).2 := by
  change (WordHashInteriorStore.run WordHashWordOverwrite.suffixCode
    (overwriteInputs (WordHashInteriorLookup.query state))).registers (.argument .initialized)=_
  rw [word_argument]
  exact (WordHashInteriorLookup.query_refinement state).2.1

def putInputs {width : Nat} (state : Store width) : Store width :=
  let key:=state.registers (.packet false .value)
  let replacement:=state.registers (.argument .live)
  let s0:=WordHashFlatCaller.write state (.packet false .fuel) key
  WordHashFlatCaller.write s0 (.packet false .value) replacement

theorem put_inputs_machine {width : Nat} (state : Store width) :
    machine (putInputs state)=WordHashWordPut.install (state.registers (.argument .live)) (machine state) := rfl

theorem put_inputs_context {width : Nat} (state : Store width) : context (putInputs state)=context state := rfl

theorem room_test {width : Nat} (state : Store width) (other : WordHashWordProgram.Machine width) :
    WordHashInteriorStore.test WordHashWordPut.room state=WordHashErasedWordProgram.test (context state) other WordHashWordPut.room := rfl

def putStored {width : Nat} (state : Store width) : Store width :=
  let searched:=backedQuery state
  if WordHashInteriorStore.test WordHashWordPut.missing searched then
    if WordHashInteriorStore.test WordHashWordPut.room searched then
      let original:=WordHashFlatCaller.run WordHashCallerIR.restoreCode searched
      let added:=WordHashInteriorStore.run WordHashWordInsert.code (putInputs original)
      WordHashInteriorStore.run (.assign .answerTag (.literal 1)) added
    else WordHashInteriorStore.run (WordHashWordPut.finishCode false) searched
  else
    let original:=WordHashFlatCaller.run WordHashCallerIR.restoreCode searched
    let changed:=overwrite original
    WordHashInteriorStore.run (WordHashWordPut.finishCode true) changed

theorem put_stored_machine {width : Nat} (state : Store width) :
    machine (putStored state)=(WordHashErasedKernels.put (context state)
      (state.registers (.argument .live)) (machine state)).1 := by
  unfold putStored WordHashErasedKernels.put
  dsimp only
  rw [WordHashInteriorStore.test_refinement,backed_query_context,backed_query_machine]
  split
  · rw [room_test _ (machine state),backed_query_context]
    split
    · simp only [WordHashInteriorStore.machine_run,WordHashInteriorStore.context_run,put_inputs_machine,put_inputs_context,
        restore_backed_machine,restore_backed_context,restore_backed_replacement]
    · simp only [WordHashInteriorStore.machine_run,backed_query_context,backed_query_machine]
  · simp only [WordHashInteriorStore.machine_run,overwrite_machine,overwrite_context,
      restore_backed_machine,restore_backed_context,restore_backed_replacement]

theorem word_fuel {width : Nat} (code : WordHashWordProgram.Code) (state : Store width) :
    WordHashInteriorLookup.fuel (WordHashInteriorStore.run code state)=WordHashInteriorLookup.fuel state :=
  word_argument code state .initialized

theorem restore_fuel {width : Nat} (state : Store width) :
    WordHashInteriorLookup.fuel (WordHashFlatCaller.run WordHashCallerIR.restoreCode state)=WordHashInteriorLookup.fuel state :=
  restore_argument state .initialized

theorem put_inputs_fuel {width : Nat} (state : Store width) :
    WordHashInteriorLookup.fuel (putInputs state)=WordHashInteriorLookup.fuel state := rfl

theorem put_stored_fuel {width : Nat} (state : Store width) :
    WordHashInteriorLookup.fuel (putStored state)=(WordHashErasedKernels.put (context state)
      (state.registers (.argument .live)) (machine state)).2 := by
  unfold putStored WordHashErasedKernels.put
  dsimp only
  rw [WordHashInteriorStore.test_refinement,backed_query_context,backed_query_machine]
  split
  · rw [room_test _ (machine state),backed_query_context]
    split
    · rw [word_fuel,word_fuel,put_inputs_fuel,restore_fuel,backed_query_fuel]
    · rw [word_fuel,backed_query_fuel]
  · rw [word_fuel,overwrite_fuel,restore_backed_context,restore_backed_machine,restore_backed_replacement]

def put {width : Nat} (replacement : Word width) (state : Store width) : Store width :=
  putStored (WordHashFlatCaller.write state (.argument .live) replacement)

theorem put_refinement {width : Nat} (replacement : Word width) (state : Store width) :
    (machine (put replacement state),WordHashInteriorLookup.fuel (put replacement state))=
      WordHashErasedKernels.put (context state) replacement (machine state) := by
  apply Prod.ext
  · unfold put
    rw [put_stored_machine,WordHashInteriorStore.context_write_argument,WordHashInteriorStore.machine_write_argument]
    rfl
  · unfold put
    rw [put_stored_fuel,WordHashInteriorStore.context_write_argument,WordHashInteriorStore.machine_write_argument]
    rfl
end DynamicLexBFS.WordHashInteriorKernels
