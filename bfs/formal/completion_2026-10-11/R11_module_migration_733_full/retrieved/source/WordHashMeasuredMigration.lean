module
public import WordHashCallMetadata

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashMeasuredMigration
open WordHashLookupPacket WordHashSeedMetadata WordHashWordProgram WordHashWordFields
open WordHashHeapMigration (State oldState newState installOld installNew)
open WordHashWordBankCalls (flatten)

structure Outcome (width : Nat) where
  state : State width
  accepted : Bool
  work : Nat
  hashes : Nat
  transfers : Nat

def Refines {width : Nat} (out : Outcome width) (state : State width) (accepted : Bool)
    (work transfers sites : Nat) : Prop :=
  out.state=state ∧ out.accepted=accepted ∧ out.transfers=transfers ∧
    out.hashes=sites ∧ out.work=work+12*sites

theorem put_value_work {width : Nat} (out : WordHashWordLookupLoop.Outcome width) (n : Nat) :
    WordHashWordPut.value {out with work:=n}=WordHashWordPut.value out := rfl

def dual {width : Nat} (ob oc nb nc : Nat) (state : State width) (om nm : Params width)
    (key value : Word width) : Outcome width :=
  let placed:=WordHashBankHashWork.put nb nc nm (newState state) key value
  let common:=30+placed.work+4
  match WordHashWordPut.value placed with
  | none => ⟨{state with memory:=placed.machine.memory},false,common+8,1,0⟩
  | some bank =>
    let both:=installNew state bank
    let erased:=WordHashBankHashWork.erase ob oc om (oldState both) key
    ⟨installOld both erased.1.bank,true,common+4+30+erased.1.work+4+8,1+erased.2,0⟩

theorem dual_refinement {width : Nat} (os ns : Bool) (ob oc nb nc : Nat) (state : State width)
    (om nm : Params width) (oh : Word width → Fin oc) (nh : Word width → Fin nc) (key value : Word width)
    (ho : DescriptorRep om oc oh) (hn : DescriptorRep nm nc nh) :
    let old:=WordHashWordDual.put ob oc nb nc state oh nh key value
    Refines (dual ob oc nb nc state om nm key value) old.state old.accepted old.work 0
      (flatten (WordHashWordMigrationCalls.dual os ns ob oc nb nc state oh nh key value)).length := by
  have hp:=WordHashBankHashWork.put_refinement nb nc nm (newState state) nh key value hn
  unfold dual
  rw [hp]
  simp only [put_value_work]
  unfold WordHashWordDual.put WordHashWordMigrationCalls.dual
  dsimp only [WordHashWordSlotPut.execute]
  cases ha : WordHashWordPut.value (WordHashWordSlotPut.execute nb nc (newState state) nh key value) with
  | none =>
    dsimp only [WordHashWordSlotPut.execute] at ha
    simp only [newState] at ha ⊢
    simp only [ha,Refines,flatten,List.flatMap_cons,List.flatMap_nil,WordHashWordBankCalls.expand,
      List.length_cons,List.length_nil,List.append_nil]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega
  | some bank =>
    dsimp only [WordHashWordSlotPut.execute] at ha
    simp only [newState] at ha ⊢
    simp only [ha]
    have he:=WordHashBankHashWork.erase_refinement ob oc om (oldState (installNew state bank)) oh key ho
    dsimp only at he
    simp only [Refines]
    rw [he.1,he.2.2.2.1,he.2.2.2.2]
    simp only [flatten,List.flatMap_cons,List.flatMap_nil,WordHashWordBankCalls.expand,List.length_cons,List.length_nil,
      List.length_append,List.append_nil,WordHashWordSlotTrace.erase,WordHashWordBankCalls.input]
    dsimp only [newState,oldState]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega

def transfer {width : Nat} (ob oc nb nc : Nat) (state : State width) (om nm : Params width) : Outcome width :=
  let loaded:=run (environment width ob oc state.oldHead state.oldCount)
    WordHashWordRecordLoad.loadCode (WordHashWordTransfer.tailInput state)
  let checked:=test (environment width ob oc state.oldHead state.oldCount) loaded.1 WordHashWordTransfer.missing
  let base:=32+loaded.2+checked.2+1
  if checked.1 then ⟨{state with memory:=loaded.1.memory},false,base+8,0,0⟩ else
    let changed:=dual ob oc nb nc {state with memory:=loaded.1.memory} om nm loaded.1.packet.key loaded.1.packet.value
    {changed with work:=base+4+changed.work+2+8}

theorem transfer_refinement {width : Nat} (os ns : Bool) (ob oc nb nc : Nat) (state : State width)
    (om nm : Params width) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (ho : DescriptorRep om oc oh) (hn : DescriptorRep nm nc nh) :
    let old:=WordHashWordTransfer.execute ob oc nb nc state oh nh
    Refines (transfer ob oc nb nc state om nm) old.state old.accepted old.work 0
      (flatten (WordHashWordMigrationCalls.transfer os ns ob oc nb nc state oh nh)).length := by
  unfold transfer WordHashWordTransfer.execute WordHashWordMigrationCalls.transfer
  dsimp only
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · let loaded:=run (environment width ob oc state.oldHead state.oldCount) WordHashWordRecordLoad.loadCode
        (WordHashWordTransfer.tailInput state)
    have hh:=dual_refinement os ns ob oc nb nc {state with memory:=loaded.1.memory}
      om nm oh nh loaded.1.packet.key loaded.1.packet.value ho hn
    dsimp only [loaded,Refines] at hh ⊢
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,by have h:=hh.2.2.2.2;omega⟩

def batch {width : Nat} (ob oc nb nc : Nat) (om nm : Params width)
    (remaining : Word width) (state : State width) : Outcome width :=
  if hz : remaining.val=0 then ⟨state,true,4,0,0⟩ else
    if state.oldCount.val=0 then ⟨state,true,8,0,0⟩ else
      let stepped:=transfer ob oc nb nc state om nm
      let tail:=batch ob oc nb nc om nm (word width (remaining.val-1)) stepped.state
      ⟨tail.state,true,8+stepped.work+5+2+tail.work+1,stepped.hashes+tail.hashes,tail.transfers+1⟩
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)]
  omega

theorem batch_refinement {width : Nat} (os ns : Bool) (ob oc nb nc : Nat) (om nm : Params width)
    (oh : Word width → Fin oc) (nh : Word width → Fin nc) (remaining : Word width) (state : State width)
    (ho : DescriptorRep om oc oh) (hn : DescriptorRep nm nc nh) :
    let old:=WordHashWordMigrationBatch.execute ob oc nb nc oh nh remaining state
    Refines (batch ob oc nb nc om nm remaining state) old.state true old.work old.transfers
      (flatten (WordHashWordMigrationCalls.batch os ns ob oc nb nc oh nh remaining state)).length := by
  generalize heq : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    by_cases hz : remaining.val=0
    · rw [batch,dite_eq_left hz,WordHashWordMigrationBatch.execute,dite_eq_left hz,
        WordHashWordMigrationCalls.batch,dite_eq_left hz]
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    · rw [batch,dite_eq_right hz,WordHashWordMigrationBatch.execute,dite_eq_right hz,
        WordHashWordMigrationCalls.batch,dite_eq_right hz]
      by_cases hc : state.oldCount.val=0
      · simp only [hc,ite_true]
        exact ⟨rfl,rfl,rfl,rfl,rfl⟩
      · simp only [hc,ite_false]
        have hs:=transfer_refinement os ns ob oc nb nc state om nm oh nh ho hn
        dsimp only [Refines] at hs
        have hv:=word_value width (remaining.val-1) (by have h:=remaining.isLt;omega)
        have ht:=ih (remaining.val-1) (by omega) (word width (remaining.val-1))
          (WordHashWordTransfer.execute ob oc nb nc state oh nh).state hv
        dsimp only [Refines] at ht ⊢
        rw [hs.1]
        simp only [flatten,List.flatMap_append,List.length_append] at hs ht ⊢
        exact ⟨ht.1,True.intro,by omega,by omega,by omega⟩

def scheduledPut {width : Nat} (ob oc nb nc : Nat) (state : State width) (om nm : Params width)
    (key value : Word width) : Outcome width :=
  let edited:=dual ob oc nb nc state om nm key value
  if edited.accepted then
    let migrated:=batch ob oc nb nc om nm (word width 4) edited.state
    ⟨migrated.state,true,20+edited.work+migrated.work,edited.hashes+migrated.hashes,migrated.transfers⟩
  else ⟨edited.state,false,14+edited.work,edited.hashes,0⟩

theorem scheduled_put_refinement {width : Nat} (os ns : Bool) (ob oc nb nc : Nat) (state : State width)
    (om nm : Params width) (oh : Word width → Fin oc) (nh : Word width → Fin nc) (key value : Word width)
    (ho : DescriptorRep om oc oh) (hn : DescriptorRep nm nc nh) :
    let old:=WordHashWordMigrationBatch.scheduledPut ob oc nb nc state oh nh key value
    Refines (scheduledPut ob oc nb nc state om nm key value) old.result.state old.accepted old.result.work old.result.transfers
      (flatten (WordHashWordScheduleCalls.put os ns ob oc nb nc state oh nh key value)).length := by
  have hd:=dual_refinement os ns ob oc nb nc state om nm oh nh key value ho hn
  dsimp only [Refines] at hd
  unfold scheduledPut WordHashWordMigrationBatch.scheduledPut WordHashWordScheduleCalls.put
  dsimp only
  rw [hd.2.1,hd.1]
  split
  · have ht:=batch_refinement os ns ob oc nb nc om nm oh nh (word width 4)
      (WordHashWordDual.put ob oc nb nc state oh nh key value).state ho hn
    dsimp only [Refines] at ht ⊢
    simp only [flatten,List.flatMap_append,List.length_append] at hd ht ⊢
    exact ⟨ht.1,True.intro,ht.2.2.1,by omega,by omega⟩
  · dsimp only [Refines]
    exact ⟨rfl,rfl,rfl,hd.2.2.2.1,by have h:=hd.2.2.2.2;omega⟩

def erase {width : Nat} (ob oc nb nc : Nat) (state : State width) (om nm : Params width)
    (key : Word width) : Outcome width :=
  let first:=WordHashBankHashWork.erase ob oc om (oldState state) key
  let both:=installOld state first.1.bank
  let second:=WordHashBankHashWork.erase nb nc nm (newState both) key
  ⟨installNew both second.1.bank,true,30+first.1.work+4+30+second.1.work+4+8,first.2+second.2,0⟩

theorem erase_refinement {width : Nat} (os ns : Bool) (ob oc nb nc : Nat) (state : State width)
    (om nm : Params width) (oh : Word width → Fin oc) (nh : Word width → Fin nc) (key : Word width)
    (ho : DescriptorRep om oc oh) (hn : DescriptorRep nm nc nh) :
    let old:=WordHashWordEraseSchedule.erase ob oc nb nc state oh nh key
    Refines (erase ob oc nb nc state om nm key) old.state true old.work 0
      (flatten (WordHashWordScheduleCalls.erase os ns ob oc nb nc state oh nh key)).length := by
  have hf:=WordHashBankHashWork.erase_refinement ob oc om (oldState state) oh key ho
  dsimp only at hf
  unfold erase WordHashWordEraseSchedule.erase WordHashWordScheduleCalls.erase
  dsimp only
  rw [hf.1,hf.2.2.2.1,hf.2.2.2.2]
  have hs:=WordHashBankHashWork.erase_refinement nb nc nm
    (newState (installOld state (WordHashWordSlotTrace.erase ob oc (oldState state) oh key).bank)) nh key hn
  dsimp only at hs
  rw [hs.1,hs.2.2.2.1,hs.2.2.2.2]
  simp only [Refines,flatten,List.flatMap_cons,List.flatMap_nil,WordHashWordBankCalls.expand,
    WordHashWordBankCalls.input,List.length_append,List.append_nil,WordHashWordSlotTrace.erase]
  dsimp only [oldState,newState]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega

def scheduledErase {width : Nat} (ob oc nb nc : Nat) (state : State width) (om nm : Params width)
    (key : Word width) : Outcome width :=
  let edited:=erase ob oc nb nc state om nm key
  let migrated:=batch ob oc nb nc om nm (word width 4) edited.state
  ⟨migrated.state,true,16+edited.work+migrated.work,edited.hashes+migrated.hashes,migrated.transfers⟩

theorem scheduled_erase_refinement {width : Nat} (os ns : Bool) (ob oc nb nc : Nat) (state : State width)
    (om nm : Params width) (oh : Word width → Fin oc) (nh : Word width → Fin nc) (key : Word width)
    (ho : DescriptorRep om oc oh) (hn : DescriptorRep nm nc nh) :
    let old:=WordHashWordEraseSchedule.scheduledErase ob oc nb nc state oh nh key
    Refines (scheduledErase ob oc nb nc state om nm key) old.state true old.work old.transfers
      (flatten (WordHashWordScheduleCalls.scheduledErase os ns ob oc nb nc state oh nh key)).length := by
  have hd:=erase_refinement os ns ob oc nb nc state om nm oh nh key ho hn
  dsimp only [Refines] at hd
  unfold scheduledErase WordHashWordEraseSchedule.scheduledErase WordHashWordScheduleCalls.scheduledErase
  dsimp only
  rw [hd.1]
  have ht:=batch_refinement os ns ob oc nb nc om nm oh nh (word width 4)
    (WordHashWordEraseSchedule.erase ob oc nb nc state oh nh key).state ho hn
  dsimp only [Refines] at ht ⊢
  simp only [flatten,List.flatMap_append,List.length_append] at hd ht ⊢
  exact ⟨ht.1,True.intro,ht.2.2.1,by omega,by omega⟩

end DynamicLexBFS.WordHashMeasuredMigration
