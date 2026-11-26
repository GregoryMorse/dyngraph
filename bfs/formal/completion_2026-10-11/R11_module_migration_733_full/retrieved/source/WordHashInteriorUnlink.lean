module
public import WordHashInteriorLookup

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorUnlink
open WordHashLookupPacket
open WordHashFlatCaller (Store)
open WordHashInteriorStore (machine context)
open WordHashInteriorLookup (fuel)
-- Explicit saved words only: no Machine, heap function, or context snapshot.
structure Saved (width : Nat) where
  address : Word width
  next : Word width
  key : Word width
  value : Word width

def save {width : Nat} (before loaded : Store width) : Saved width :=
  ⟨before.registers (.packet false .cursor),loaded.registers (.packet false .next),
    loaded.registers (.packet false .key),loaded.registers (.packet false .value)⟩

-- Ten concrete packet-register writes from popped words/literals and the actual
-- returned cursor. The shared RAM is never copied or replaced by a saved heap.
def restore {width : Nat} (saved : Saved width) (state : Store width) : Store width :=
  let next:=state.registers (.packet false .cursor)
  let s0:=WordHashFlatCaller.write state (.packet false .control) (word width 0)
  let s1:=WordHashFlatCaller.write s0 (.packet false .fuel) (word width 0)
  let s2:=WordHashFlatCaller.write s1 (.packet false .cursor) saved.address
  let s3:=WordHashFlatCaller.write s2 (.packet false .query) (word width 0)
  let s4:=WordHashFlatCaller.write s3 (.packet false .nodeTag) (word width 1)
  let s5:=WordHashFlatCaller.write s4 (.packet false .key) saved.key
  let s6:=WordHashFlatCaller.write s5 (.packet false .value) saved.value
  let s7:=WordHashFlatCaller.write s6 (.packet false .next) next
  let s8:=WordHashFlatCaller.write s7 (.packet false .answerTag) (word width 0)
  WordHashFlatCaller.write s8 (.packet false .answer) (word width 0)

theorem restore_machine {width : Nat} (saved : Saved width) (state : Store width) :
    machine (restore saved state)=WordHashWordUnlinkBlocks.restore (machine state).memory
      saved.address saved.key saved.value (machine state).packet.cursor := by rfl

theorem restore_context {width : Nat} (saved : Saved width) (state : Store width) :
    context (restore saved state)=context state := by rfl

def entered {width : Nat} (before loaded : Store width) : Store width :=
  WordHashFlatCaller.write (WordHashInteriorStore.run WordHashWordUnlinkBlocks.moveCode loaded)
    (.argument .initialized) (word width ((fuel before).val-1))

theorem entered_fuel {width : Nat} (before loaded : Store width) :
    fuel (entered before loaded)=word width ((fuel before).val-1) := rfl

theorem entered_machine {width : Nat} (before loaded : Store width) :
    machine (entered before loaded)=WordHashErasedWordProgram.run (context loaded) WordHashWordUnlinkBlocks.moveCode (machine loaded) := by
  rw [entered,WordHashInteriorStore.machine_write_argument,WordHashInteriorStore.machine_run]

theorem entered_context {width : Nat} (before loaded : Store width) :
    context (entered before loaded)=context loaded := by
  rw [entered,WordHashInteriorStore.context_write_argument,WordHashInteriorStore.context_run]

def unlink {width : Nat} (stack : List (Saved width)) (state : Store width) : Store width × List (Saved width) :=
  if _hz : (fuel state).val=0 then (state,stack) else
    if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull state then (state,stack) else
      let loaded:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state
      if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded then (loaded,stack) else
        if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch loaded then
          (WordHashInteriorStore.run WordHashWordUnlinkBlocks.clearCode loaded,stack)
        else
          let tail:=unlink (save state loaded::stack) (entered state loaded)
          match tail.2 with
          | [] => tail
          | saved::rest =>
            if (tail.1.registers (.packet false .cursor)).val=saved.next.val then
              (WordHashFlatCaller.write tail.1 (.packet false .cursor) saved.address,rest)
            else (WordHashInteriorStore.run WordHashWordUnlinkBlocks.writeCode (restore saved tail.1),rest)
termination_by (fuel state).val
decreasing_by
  rw [entered_fuel,word_value width _ (by have h:=(fuel state).isLt;omega)]
  omega

theorem read_packet {width : Nat} (state : Store width) (reg : WordHashScalarLanguage.Reg) :
    state.registers (.packet false reg)=WordHashScalarLanguage.get (machine state).packet reg := by
  cases reg <;> rfl

theorem back_machine {width : Nat} (state : Store width) (address : Word width) :
    machine (WordHashFlatCaller.write state (.packet false .cursor) address)=WordHashWordUnlink.back address (machine state) := rfl

theorem back_context {width : Nat} (state : Store width) (address : Word width) :
    context (WordHashFlatCaller.write state (.packet false .cursor) address)=context state := rfl

def observe {width : Nat} (out : Store width × List (Saved width)) :
    WordHashWordProgram.Machine width × WordHashWordProgram.Context width × List (Saved width) :=
  (machine out.1,context out.1,out.2)

theorem unlink_refinement {width : Nat} (stack : List (Saved width)) (state : Store width) :
    observe (unlink stack state)=(WordHashErasedKernels.unlink (context state) (fuel state) (machine state),context state,stack) := by
  generalize hn : (fuel state).val=n
  induction n using Nat.strongRecOn generalizing state stack with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state).val=0
    · simp [unlink,WordHashErasedKernels.unlink,hz,observe]
    · let loaded:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state
      have hd : (fuel (entered state loaded)).val<(fuel state).val := by
        rw [entered_fuel,word_value width _ (by have h:=(fuel state).isLt;omega)];omega
      have hi:=ih _ hd (state:=entered state loaded) (stack:=save state loaded::stack) rfl
      have hm:=congrArg Prod.fst hi
      have hc:=congrArg (fun out=>out.2.1) hi
      have hs:=congrArg (fun out=>out.2.2) hi
      simp only [observe] at hm hc hs
      simp only [entered_machine,entered_fuel,entered_context,loaded,
        WordHashInteriorStore.machine_run,WordHashInteriorStore.context_run] at hm hc
      dsimp only [loaded] at hs
      rw [unlink,WordHashErasedKernels.unlink]
      simp only [hz,dite_false,WordHashInteriorStore.test_refinement,
        WordHashInteriorStore.machine_run,WordHashInteriorStore.context_run]
      split
      · rfl
      · split
        · simp only [observe,WordHashInteriorStore.machine_run,WordHashInteriorStore.context_run]
        · split
          · simp only [observe,WordHashInteriorStore.machine_run,WordHashInteriorStore.context_run]
          · rw [hs]
            generalize ht : unlink (save state loaded::stack) (entered state loaded)=tail at hm hc ⊢
            simp only [save,read_packet,WordHashScalarLanguage.get,WordHashInteriorStore.machine_run,hm]
            split
            · simp_all only [observe,back_machine,back_context]
            · simp_all only [observe,WordHashInteriorStore.machine_run,WordHashInteriorStore.context_run,
                restore_machine,restore_context]
end DynamicLexBFS.WordHashInteriorUnlink
