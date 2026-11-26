module
public import WordHashWordMigrationCalls
public import WordHashWordScheduleSites

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordScheduleCalls
open WordHashLookupPacket WordHashHeapMigration WordHashWordBankCalls
open WordHashWordMigrationCalls

def erase {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (state : State width) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (key : Word width) : List (Call width) :=
  let first:=WordHashWordSlotTrace.erase oldStart oldCap (oldState state) oldHash key
  let both:=installOld state first.bank
  [⟨oldLane,oldStart,oldCap,oldHash,oldState state,key,.erase⟩,
    ⟨newLane,newStart,newCap,newHash,newState both,key,.erase⟩]

theorem erase_expansion {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (state : State width) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (key : Word width) :
    flatten (erase oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key)=
      WordHashWordScheduleSites.eraseEvents oldStart oldCap newStart newCap state oldHash newHash key := by
  simp only [erase,flatten,List.flatMap_cons,List.flatMap_nil,expand,input,List.append_nil,
    WordHashWordScheduleSites.eraseEvents,WordHashWordSlotTrace.erase,oldState,newState]

def put {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (state : State width) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (key value : Word width) : List (Call width) :=
  let edited:=WordHashWordDual.put oldStart oldCap newStart newCap state oldHash newHash key value
  if edited.accepted then
    dual oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key value ++
    batch oldLane newLane oldStart oldCap newStart newCap oldHash newHash (word width 4) edited.state
  else dual oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key value

theorem put_expansion {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (state : State width) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (key value : Word width) :
    flatten (put oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key value)=
      WordHashWordScheduleSites.putEvents oldStart oldCap newStart newCap state oldHash newHash key value := by
  unfold put WordHashWordScheduleSites.putEvents
  dsimp only
  split
  · have hd:=dual_expansion oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key value
    have hb:=batch_expansion oldLane newLane oldStart oldCap newStart newCap oldHash newHash (word width 4)
      (WordHashWordDual.put oldStart oldCap newStart newCap state oldHash newHash key value).state
    simp only [flatten,List.flatMap_append] at hd hb ⊢
    rw [hd,hb]
  · exact dual_expansion oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key value

def scheduledErase {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (state : State width) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (key : Word width) : List (Call width) :=
  erase oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key ++
  batch oldLane newLane oldStart oldCap newStart newCap oldHash newHash (word width 4)
    (WordHashWordEraseSchedule.erase oldStart oldCap newStart newCap state oldHash newHash key).state

theorem scheduled_erase_expansion {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (state : State width) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (key : Word width) :
    flatten (scheduledErase oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key)=
      WordHashWordScheduleSites.scheduledEraseEvents oldStart oldCap newStart newCap state oldHash newHash key := by
  have he:=erase_expansion oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key
  have hb:=batch_expansion oldLane newLane oldStart oldCap newStart newCap oldHash newHash (word width 4)
    (WordHashWordEraseSchedule.erase oldStart oldCap newStart newCap state oldHash newHash key).state
  simp only [scheduledErase,WordHashWordScheduleSites.scheduledEraseEvents,flatten,List.flatMap_append] at he hb ⊢
  rw [he,hb]

theorem scheduled_erase_bounds {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (state : State width) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (key : Word width) (hw : 7<2^width) :
    let out:=WordHashWordEraseSchedule.scheduledErase oldStart oldCap newStart newCap state oldHash newHash key
    let calls:=scheduledErase oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key
    out.work≤616+560*out.transfers+charge calls ∧ calls.length≤8+5*out.transfers := by
  have h:=WordHashWordScheduleSites.scheduled_erase_work_length oldStart oldCap newStart newCap state oldHash newHash key hw
  exact transport_bounds _ _ _ _ _ (scheduled_erase_expansion oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key) h.1 h.2

theorem put_bounds {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (state : State width) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (key value : Word width) (hw : 7<2^width) :
    let out:=WordHashWordMigrationBatch.scheduledPut oldStart oldCap newStart newCap state oldHash newHash key value
    let calls:=put oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key value
    out.result.work≤416+560*out.result.transfers+charge calls ∧ calls.length≤5+5*out.result.transfers := by
  have h:=WordHashWordScheduleSites.put_work_length oldStart oldCap newStart newCap state oldHash newHash key value hw
  exact transport_bounds _ _ _ _ _ (put_expansion oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key value) h.1 h.2

end DynamicLexBFS.WordHashWordScheduleCalls
