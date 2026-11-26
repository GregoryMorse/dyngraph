module
public import WordHashErasedWordProgram
public import WordHashABIBank

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashErasedKernels
open WordHashLookupPacket
open WordHashWordProgram (Context Machine)
open WordHashErasedWordProgram (run evaluate test)

def lookup {width : Nat} (context : Context width) (remaining : Word width) (state : Machine width) : Machine width × Word width :=
  if hz : remaining.val=0 then (state,remaining) else
    if test context state WordHashWordLookupLoop.active then
      lookup context (word width (remaining.val-1)) (run context WordHashWordPacketStep.code state)
    else (state,remaining)
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)]
  omega

theorem lookup_erasure {width : Nat} (context : Context width) (remaining : Word width) (state : Machine width) :
    lookup context remaining state=((WordHashWordLookupLoop.execute context remaining state).machine,
      (WordHashWordLookupLoop.execute context remaining state).remaining) := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    by_cases hz : remaining.val=0
    · rw [lookup,WordHashWordLookupLoop.execute];simp only [hz,dite_true]
    · have hd : (word width (remaining.val-1)).val<remaining.val := by
        rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
      have hi:=fun next=>ih _ hd (word width (remaining.val-1)) next rfl
      rw [lookup,WordHashWordLookupLoop.execute]
      simp only [hz,dite_false,
        WordHashErasedWordProgram.test_erasure,WordHashErasedWordProgram.run_erasure]
      split
      · rw [hi] <;> (split <;> rfl)
      · rfl

def query {width : Nat} (context : Context width) (state : Machine width) : Machine width × Word width :=
  let prepared:=run context WordHashWordQueryProgram.setupCode state
  lookup context (evaluate context prepared WordHashWordQueryProgram.budgetCode) prepared

theorem query_erasure {width : Nat} (context : Context width) (state : Machine width) :
    query context state=((WordHashWordQueryProgram.execute context state).machine,
      (WordHashWordQueryProgram.execute context state).remaining) := by
  simp only [query,WordHashWordQueryProgram.execute,WordHashErasedWordProgram.run_erasure,
    WordHashErasedWordProgram.evaluate_erasure,lookup_erasure]

def overwrite {width : Nat} (context : Context width) (replacement : Word width) (state : Machine width) : Machine width × Word width :=
  let searched:=query context state
  (run context WordHashWordOverwrite.suffixCode (WordHashWordOverwrite.install replacement searched.1),searched.2)

theorem overwrite_erasure {width : Nat} (context : Context width) (replacement : Word width) (state : Machine width) :
    overwrite context replacement state=((WordHashWordOverwrite.execute context replacement state).machine,
      (WordHashWordOverwrite.execute context replacement state).remaining) := by
  simp only [overwrite,WordHashWordOverwrite.execute,query_erasure,WordHashErasedWordProgram.run_erasure]

def put {width : Nat} (context : Context width) (replacement : Word width) (state : Machine width) : Machine width × Word width :=
  let searched:=query context state
  if test context searched.1 WordHashWordPut.missing then
    if test context state WordHashWordPut.room then
      let added:=run context WordHashWordInsert.code (WordHashWordPut.install replacement state)
      (run context (.assign .answerTag (.literal 1)) added,searched.2)
    else (run context (WordHashWordPut.finishCode false) searched.1,searched.2)
  else
    let changed:=overwrite context replacement state
    (run context (WordHashWordPut.finishCode true) changed.1,changed.2)

theorem put_erasure {width : Nat} (context : Context width) (replacement : Word width) (state : Machine width) :
    put context replacement state=((WordHashWordPut.execute context replacement state).machine,
      (WordHashWordPut.execute context replacement state).remaining) := by
  simp only [put,WordHashWordPut.execute,query_erasure,overwrite_erasure,
    WordHashErasedWordProgram.run_erasure,WordHashErasedWordProgram.test_erasure]
  split
  · split <;> rfl
  · rfl

def unlink {width : Nat} (context : Context width) (remaining : Word width) (state : Machine width) : Machine width :=
  if hz : remaining.val=0 then state else
    if test context state WordHashWordUnlinkBlocks.isNull then state else
      let loaded:=run context WordHashWordRecordLoad.loadCode state
      if test context loaded WordHashWordUnlinkBlocks.isMissing then loaded else
        if test context loaded WordHashWordUnlinkBlocks.isMatch then
          run context WordHashWordUnlinkBlocks.clearCode loaded
        else
          let moved:=run context WordHashWordUnlinkBlocks.moveCode loaded
          let tail:=unlink context (word width (remaining.val-1)) moved
          if tail.packet.cursor.val=loaded.packet.next.val then WordHashWordUnlink.back state.packet.cursor tail
          else
            let restored:=WordHashWordUnlinkBlocks.restore tail.memory state.packet.cursor loaded.packet.key loaded.packet.value tail.packet.cursor
            run context WordHashWordUnlinkBlocks.writeCode restored
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)]
  omega

theorem unlink_erasure {width : Nat} (context : Context width) (remaining : Word width) (state : Machine width) :
    unlink context remaining state=(WordHashWordUnlink.execute context remaining state).machine := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    by_cases hz : remaining.val=0
    · rw [unlink,WordHashWordUnlink.execute];simp only [hz,dite_true]
    · have hd : (word width (remaining.val-1)).val<remaining.val := by
        rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
      have hi:=fun next=>ih _ hd (word width (remaining.val-1)) next rfl
      rw [unlink,WordHashWordUnlink.execute]
      simp only [hz,dite_false,
        WordHashErasedWordProgram.test_erasure,WordHashErasedWordProgram.run_erasure]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rw [hi] <;> (split <;> rfl)

def unlinkChain {width : Nat} (context : Context width) (state : Machine width) : Machine width :=
  let prepared:=run context WordHashWordUnlinkBound.setupCode state
  let unlinked:=unlink context (evaluate context prepared (.add (.metadata .live) (.literal 1))) prepared
  run context WordHashWordHeadWrite.writeHeadCode (WordHashWordUnlinkBound.headInputs context state.packet.query unlinked)

theorem unlink_chain_erasure {width : Nat} (context : Context width) (state : Machine width) :
    unlinkChain context state=(WordHashWordUnlinkBound.executeChain context state).machine := by
  simp only [unlinkChain,WordHashWordUnlinkBound.executeChain,WordHashErasedWordProgram.run_erasure,
    WordHashErasedWordProgram.evaluate_erasure,unlink_erasure]
end DynamicLexBFS.WordHashErasedKernels
