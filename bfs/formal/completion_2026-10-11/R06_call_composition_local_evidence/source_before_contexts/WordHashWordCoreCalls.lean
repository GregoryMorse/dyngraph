import WordHashWordCallContext

set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordCoreCalls
open WordHashLookupPacket WordHashWordFields WordHashArenaMode
open WordHashResizeMode (Edit)
open WordHashWordBankCalls WordHashWordMigrationCalls
open WordHashHeapMigration (oldState newState)

theorem charge_append {width : Nat} (left right : List (Call width)) :
    charge (left++right)=charge left+charge right := by
  simp only [charge,List.map_append,List.sum_append]

theorem dual_accounting {width : Nat} (os ns : Bool) (ob oc nb nc : Nat)
    (state : WordHashHeapMigration.State width) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (key value : Word width) :
    let out:=WordHashWordDual.put ob oc nb nc state oh nh key value
    let calls:=dual os ns ob oc nb nc state oh nh key value
    charge calls=out.putWork+out.eraseWork ∧ calls.length≤2 := by
  unfold dual WordHashWordDual.put
  dsimp only [WordHashWordSlotPut.execute,newState]
  split <;> simp_all [charge,work,WordHashWordSlotPut.execute,WordHashWordSlotTrace.erase,oldState]

theorem transfer_accounting {width : Nat} (os ns : Bool) (ob oc nb nc : Nat)
    (state : WordHashHeapMigration.State width) (oh : Word width → Fin oc) (nh : Word width → Fin nc) :
    let out:=WordHashWordTransfer.execute ob oc nb nc state oh nh
    let calls:=transfer os ns ob oc nb nc state oh nh
    charge calls=out.putWork+out.eraseWork ∧ calls.length≤2 := by
  unfold transfer WordHashWordTransfer.execute
  dsimp only
  split
  · change 0=0 ∧ 0≤2
    exact ⟨rfl,by decide⟩
  · exact dual_accounting os ns ob oc nb nc _ oh nh _ _

theorem batch_accounting {width : Nat} (os ns : Bool) (ob oc nb nc : Nat)
    (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (remaining : Word width) (state : WordHashHeapMigration.State width) :
    let out:=WordHashWordMigrationBatch.execute ob oc nb nc oh nh remaining state
    let calls:=batch os ns ob oc nb nc oh nh remaining state
    charge calls=out.putWork+out.eraseWork ∧ calls.length≤2*out.transfers := by
  generalize heq : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    by_cases hz : remaining.val=0
    · rw [batch,dite_eq_left hz,WordHashWordMigrationBatch.execute,dite_eq_left hz]
      change 0=0 ∧ 0≤0
      exact ⟨rfl,Nat.le_refl _⟩
    · rw [batch,dite_eq_right hz,WordHashWordMigrationBatch.execute,dite_eq_right hz]
      by_cases hc : state.oldCount.val=0
      · simp only [hc,ite_true]
        change 0=0 ∧ 0≤0
        exact ⟨rfl,Nat.le_refl _⟩
      · simp only [hc,ite_false]
        have hv:=word_value width (remaining.val-1) (by have h:=remaining.isLt;omega)
        have ht:=ih (remaining.val-1) (by omega) (word width (remaining.val-1))
          (WordHashWordTransfer.execute ob oc nb nc state oh nh).state hv
        have hh:=transfer_accounting os ns ob oc nb nc state oh nh
        dsimp only at ht hh
        rw [charge_append,List.length_append]
        exact ⟨by rw [hh.1,ht.1];omega,by have h:=hh.2;have h':=ht.2;omega⟩

theorem erase_accounting {width : Nat} (os ns : Bool) (ob oc nb nc : Nat)
    (state : WordHashHeapMigration.State width) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (key : Word width) :
    let out:=WordHashWordEraseSchedule.erase ob oc nb nc state oh nh key
    let calls:=WordHashWordScheduleCalls.erase os ns ob oc nb nc state oh nh key
    charge calls=out.putWork+out.eraseWork ∧ calls.length=2 := by
  simp only [WordHashWordScheduleCalls.erase,WordHashWordEraseSchedule.erase,charge,List.map,
    List.sum_cons,List.sum_nil,work,WordHashWordSlotTrace.erase,oldState,newState,List.length_cons,List.length_nil]
  exact ⟨by omega,True.intro⟩

theorem put_accounting {width : Nat} (os ns : Bool) (ob oc nb nc : Nat)
    (state : WordHashHeapMigration.State width) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (key value : Word width) :
    let out:=WordHashWordMigrationBatch.scheduledPut ob oc nb nc state oh nh key value
    let calls:=WordHashWordScheduleCalls.put os ns ob oc nb nc state oh nh key value
    charge calls=out.result.putWork+out.result.eraseWork ∧ calls.length≤2+2*out.result.transfers := by
  have hh:=dual_accounting os ns ob oc nb nc state oh nh key value
  have ht:=batch_accounting os ns ob oc nb nc oh nh (word width 4)
    (WordHashWordDual.put ob oc nb nc state oh nh key value).state
  dsimp only at hh ht
  unfold WordHashWordScheduleCalls.put WordHashWordMigrationBatch.scheduledPut
  dsimp only
  split
  · dsimp only
    rw [charge_append,List.length_append]
    exact ⟨by rw [hh.1,ht.1];omega,by have h:=hh.2;have h':=ht.2;omega⟩
  · dsimp only
    exact ⟨hh.1,by have h:=hh.2;omega⟩

theorem scheduled_erase_accounting {width : Nat} (os ns : Bool) (ob oc nb nc : Nat)
    (state : WordHashHeapMigration.State width) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (key : Word width) :
    let out:=WordHashWordEraseSchedule.scheduledErase ob oc nb nc state oh nh key
    let calls:=WordHashWordScheduleCalls.scheduledErase os ns ob oc nb nc state oh nh key
    charge calls=out.putWork+out.eraseWork ∧ calls.length≤2+2*out.transfers := by
  have hh:=erase_accounting os ns ob oc nb nc state oh nh key
  have ht:=batch_accounting os ns ob oc nb nc oh nh (word width 4)
    (WordHashWordEraseSchedule.erase ob oc nb nc state oh nh key).state
  dsimp only at hh ht
  unfold WordHashWordScheduleCalls.scheduledErase WordHashWordEraseSchedule.scheduledErase
  dsimp only
  rw [charge_append,List.length_append]
  exact ⟨by rw [hh.1,ht.1];omega,by rw [hh.2];have h:=ht.2;omega⟩

def normalizedCalls {width : Nat} (limit : Nat) (current : State width) (edit : Edit width) : List (Call width) :=
  match current.layout,edit with
  | .single cap hash slot,.put key value =>
    [⟨slot,WordHashArena.base limit slot,cap,hash,singleState current,key,.put value⟩]
  | .single cap hash slot,.erase key =>
    [⟨slot,WordHashArena.base limit slot,cap,hash,singleState current,key,.erase⟩]
  | .active oc nc oh nh os ns,.put key value =>
    WordHashWordScheduleCalls.put os ns (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState current) oh nh key value
  | .active oc nc oh nh os ns,.erase key =>
    WordHashWordScheduleCalls.scheduledErase os ns (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState current) oh nh key

def calls {width : Nat} (limit : Nat) (state : State width) (edit : Edit width) : List (Call width) :=
  normalizedCalls limit (WordHashWordArenaCore.normalize state).1 edit

theorem bankwork_accounting {width : Nat} (limit : Nat) (state : State width) (edit : Edit width) :
    let out:=WordHashWordArenaCore.execute limit state edit
    charge (calls limit state edit)=out.bankWork ∧ (calls limit state edit).length≤2+2*out.transfers := by
  unfold WordHashWordArenaCore.execute calls normalizedCalls
  dsimp only
  generalize he : (WordHashWordArenaCore.normalize state).1=current
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | single cap hash slot =>
    cases edit with
    | put key value =>
      simp only []
      split <;> simp only [charge,List.map,List.sum_cons,List.sum_nil,work,
        WordHashWordSlotPut.execute,singleState,List.length_cons,List.length_nil] <;> exact ⟨rfl,by decide⟩
    | erase key =>
      simp only [charge,List.map,List.sum_cons,List.sum_nil,work,WordHashWordSlotTrace.erase,
        singleState,List.length_cons,List.length_nil]
      exact ⟨rfl,by decide⟩
  | active oc nc oh nh os ns =>
    let s : State width:=⟨arena,.active oc nc oh nh os ns,head,count,otherHead,otherCount⟩
    cases edit with
    | put key value => exact put_accounting os ns _ oc _ nc (dualState s) oh nh key value
    | erase key => exact scheduled_erase_accounting os ns _ oc _ nc (dualState s) oh nh key

theorem work_count {width : Nat} (limit : Nat) (state : State width) (edit : Edit width)
    (contents : Nat → Option Nat) (ho : Owned limit state)
    (hv : WordHashResizeMode.Valid (view limit state) contents) :
    let out:=WordHashWordArenaCore.execute limit state edit
    out.work≤320+432*out.transfers+charge (calls limit state edit) ∧
      (calls limit state edit).length≤2+2*out.transfers := by
  have hr:=WordHashWordArenaCore.refinement limit state edit ho contents hv
  have hc:=bankwork_accounting limit state edit
  dsimp only at hr hc ⊢
  rw [hc.1]
  exact ⟨hr.2.1,hc.2⟩

end DynamicLexBFS.WordHashWordCoreCalls
