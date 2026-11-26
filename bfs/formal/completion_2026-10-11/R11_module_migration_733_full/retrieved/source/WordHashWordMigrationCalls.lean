module
public import WordHashWordBankCalls

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordMigrationCalls
open WordHashLookupPacket WordHashWordFields WordHashWordProgram
open WordHashHeapMigration (State oldState newState installNew)
open WordHashWordBankCalls

def dual {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (state : State width) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (key value : Word width) : List (Call width) :=
  let placed:=WordHashWordSlotPut.execute newStart newCap (newState state) newHash key value
  let first : Call width:=⟨newLane,newStart,newCap,newHash,newState state,key,.put value⟩
  match WordHashWordPut.value placed with
  | none => [first]
  | some bank =>
    let both:=installNew state bank
    [first,⟨oldLane,oldStart,oldCap,oldHash,oldState both,key,.erase⟩]

theorem dual_expansion {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (state : State width) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (key value : Word width) :
    flatten (dual oldLane newLane oldStart oldCap newStart newCap state oldHash newHash key value)=
      WordHashWordDualSites.events oldStart oldCap newStart newCap state oldHash newHash key value := by
  unfold dual WordHashWordDualSites.events
  dsimp only [WordHashWordSlotPut.execute]
  split <;> simp_all only [newState,oldState,flatten,List.flatMap_cons,List.flatMap_nil,
    expand,input,WordHashWordSlotPut.execute,List.append_nil] <;> rfl

def transfer {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (state : State width) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) : List (Call width) :=
  let loaded:=run (environment width oldStart oldCap state.oldHead state.oldCount)
    WordHashWordRecordLoad.loadCode (WordHashWordTransfer.tailInput state)
  if (test (environment width oldStart oldCap state.oldHead state.oldCount) loaded.1 WordHashWordTransfer.missing).1 then [] else
    dual oldLane newLane oldStart oldCap newStart newCap {state with memory:=loaded.1.memory}
      oldHash newHash loaded.1.packet.key loaded.1.packet.value

theorem transfer_expansion {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (state : State width) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) :
    flatten (transfer oldLane newLane oldStart oldCap newStart newCap state oldHash newHash)=
      WordHashWordTransferSites.events oldStart oldCap newStart newCap state oldHash newHash := by
  unfold transfer WordHashWordTransferSites.events
  dsimp only
  split
  · rfl
  · exact dual_expansion oldLane newLane oldStart oldCap newStart newCap _ oldHash newHash _ _

def batch {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (remaining : Word width) (state : State width) : List (Call width) :=
  if _hz : remaining.val=0 then [] else
    if state.oldCount.val=0 then [] else
      transfer oldLane newLane oldStart oldCap newStart newCap state oldHash newHash ++
      batch oldLane newLane oldStart oldCap newStart newCap oldHash newHash (word width (remaining.val-1))
        (WordHashWordTransfer.execute oldStart oldCap newStart newCap state oldHash newHash).state
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)]
  omega

theorem batch_expansion {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (remaining : Word width) (state : State width) :
    flatten (batch oldLane newLane oldStart oldCap newStart newCap oldHash newHash remaining state)=
      WordHashWordBatchSites.events oldStart oldCap newStart newCap oldHash newHash remaining state := by
  generalize heq : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    by_cases hz : remaining.val=0
    · rw [batch,dite_eq_left hz,WordHashWordBatchSites.events,dite_eq_left hz]
      rfl
    · rw [batch,dite_eq_right hz,WordHashWordBatchSites.events,dite_eq_right hz]
      by_cases hc : state.oldCount.val=0
      · simp only [hc,ite_true];rfl
      · simp only [hc,ite_false]
        have hv:=word_value width (remaining.val-1) (by have h:=remaining.isLt;omega)
        have hi:=ih (remaining.val-1) (by omega) (word width (remaining.val-1))
          (WordHashWordTransfer.execute oldStart oldCap newStart newCap state oldHash newHash).state hv
        have ht:=transfer_expansion oldLane newLane oldStart oldCap newStart newCap state oldHash newHash
        simp only [flatten,List.flatMap_append] at ht hi ⊢
        rw [ht,hi]

theorem batch_bounds {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (remaining : Word width) (state : State width) (hw : 7<2^width) :
    let out:=WordHashWordMigrationBatch.execute oldStart oldCap newStart newCap oldHash newHash remaining state
    let calls:=batch oldLane newLane oldStart oldCap newStart newCap oldHash newHash remaining state
    out.work≤560*out.transfers+8+charge calls ∧ calls.length≤5*out.transfers := by
  have h:=WordHashWordBatchSites.work_and_length oldStart oldCap newStart newCap oldHash newHash remaining state hw
  exact transport_bounds _ _ _ _ _ (batch_expansion oldLane newLane oldStart oldCap newStart newCap oldHash newHash remaining state) h.1 h.2

end DynamicLexBFS.WordHashWordMigrationCalls
