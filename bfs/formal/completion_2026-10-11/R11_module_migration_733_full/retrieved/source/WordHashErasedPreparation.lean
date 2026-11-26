module
public import WordHashErasedResidentIR
public import WordHashErasedWordProgram
public import WordHashResidentPreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashErasedPreparation
open WordHashLookupPacket WordHashFlatControl
open WordHashWordProgram (Context Machine)
open WordHashResidentLifecycle (normalizeCode enterCode initializeCode)
def target {width : Nat} (context : Context width) (machine : Machine width) : Option (Word width) :=
  if WordHashErasedWordProgram.test context machine (.equal (.metadata .live) (.metadata .capacity)) then
    let twice:=WordHashErasedWordProgram.evaluate context machine (.multiply (.literal 2) (.metadata .capacity))
    if WordHashErasedWordProgram.test context machine (.less (.multiply (.literal 2) (.metadata .capacity)) (.literal 4)) then
      some (WordHashErasedWordProgram.evaluate context machine (.literal 4)) else some twice
  else if WordHashErasedWordProgram.test context machine (.less (.metadata .capacity) (.literal 8)) then none else
    if WordHashErasedWordProgram.test context machine (.less (.metadata .capacity) (.multiply (.literal 4) (.metadata .live))) then none
    else some (word width (context.capacity.val/2))
theorem target_erasure {width : Nat} (context : Context width) (machine : Machine width) :
    target context machine=(WordHashWordResizeTarget.execute context machine).1 := by
  simp only [target,WordHashWordResizeTarget.execute,WordHashWordResizeTarget.half,
    WordHashErasedWordProgram.test_erasure,WordHashErasedWordProgram.evaluate_erasure]
  repeat' first | rfl | split
def reserve {width : Nat} (limit : Word width) (arena : WordHashArena.State width) (requested : Word width) : Option (WordHashArena.State width × Bool) :=
  let context : Context width:=⟨arena.second,limit,arena.first,requested⟩
  let machine:=WordHashWordErase.entry ⟨arena.memory,arena.first,arena.second⟩ (word width 0) requested (word width 0) (word width 0)
  if WordHashErasedWordProgram.test context machine (.less (.literal 0) (.metadata .live)) then
    if WordHashErasedWordProgram.test context machine (.less (.metadata .capacity) (.metadata .live)) then none else
      if WordHashErasedWordProgram.test context machine (.equal (.metadata .initialized) (.literal 0)) then
        some ({arena with first:=requested},false)
      else if WordHashErasedWordProgram.test context machine (.equal (.metadata .start) (.literal 0)) then
        some ({arena with second:=requested},true) else none
  else none
theorem reserve_erasure {width : Nat} (limit : Word width) (arena : WordHashArena.State width) (requested : Word width) :
    reserve limit arena requested=(WordHashWordReservation.execute limit arena requested).1 := by
  simp only [reserve,WordHashWordReservation.execute,WordHashErasedWordProgram.test_erasure]
  repeat' first | rfl | split
def prepare {width : Nat} (limit : Word width) (heap : Word width → Word width) (frame : Frame width)
    (supply : Option (Word width)) : Option (Frame width) :=
  let current:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) normalizeCode frame
  if current.tag.val=1 then some current else
    let context : Context width:=⟨word width 0,current.oldCapacity,current.head,current.count⟩
    let machine:=WordHashWordErase.entry ⟨heap,current.head,current.count⟩ (word width 0) current.count (word width 0) (word width 0)
    match target context machine with
    | none => some current
    | some destination => match supply with
      | none => none
      | some requested =>
        let comparison : Context width:=⟨requested,destination,word width 0,word width 0⟩
        if WordHashErasedWordProgram.test comparison machine (.equal (.metadata .start) (.metadata .capacity)) then
          let arena : WordHashArena.State width:=⟨current.firstReserved,current.secondReserved,heap⟩
          match reserve limit arena requested with
          | none => none
          | some (next,lane) => some (WordHashErasedResidentIR.run ⟨requested,flag width lane,next.first,next.second⟩
              (.sequence enterCode normalizeCode) current)
        else none
theorem prepare_erasure {width : Nat} (limit : Word width) (heap : Word width → Word width) (frame : Frame width)
    (supply : Option (Word width)) :
    prepare limit heap frame supply=(WordHashResidentPreparation.prepare limit heap frame supply).1 := by
  simp only [prepare,WordHashResidentPreparation.prepare,WordHashErasedResidentIR.run_erasure,target_erasure,
    reserve_erasure,WordHashErasedWordProgram.test_erasure]
  repeat' first | rfl | (split <;> try simp_all only [])
def initializePrepare {width : Nat} (limit : Word width) (heap : Word width → Word width)
    (metadata : Context width) (frame : Frame width) (supply : Option (Word width)) : Option (Frame width) :=
  prepare limit heap (WordHashErasedResidentIR.run metadata initializeCode frame) supply
theorem initialize_prepare_erasure {width : Nat} (limit : Word width) (heap : Word width → Word width)
    (metadata : Context width) (frame : Frame width) (supply : Option (Word width)) :
    initializePrepare limit heap metadata frame supply=(WordHashResidentPreparation.initializePrepare limit heap metadata frame supply).1 := by
  simp only [initializePrepare,WordHashResidentPreparation.initializePrepare,WordHashErasedResidentIR.run_erasure,prepare_erasure]
end DynamicLexBFS.WordHashErasedPreparation
