module
public import WordHashWordMigrationBatch

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordEraseSchedule
open WordHashLookupPacket WordHashWordFields
open WordHashHeapMigration (State oldState newState view installOld installNew)

-- Each bank call copies metadata (8), ten registers (20), and calls (2).
-- Each install copies two returned counters (4); the four-counter return costs 8.
def erase {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key : Word width) : WordHashWordDual.Outcome width :=
  let first:=WordHashWordErase.execute oldStart oldCap state.oldHead state.oldCount oldHash
    (WordHashWordErase.entry (oldState state) (word width (oldHash key).val) state.oldCount key (word width 0))
  let both:=installOld state first.bank
  let second:=WordHashWordErase.execute newStart newCap both.newHead both.newCount newHash
    (WordHashWordErase.entry (newState both) (word width (newHash key).val) both.newCount key (word width 0))
  ⟨installNew both second.bank,true,30+first.work+4+30+second.work+4+8,
    1+max first.frames second.frames,0,first.work+second.work,first.visits+second.visits,0,2⟩

theorem refinement {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let out:=erase oldStart oldCap newStart newCap state oldHash newHash key
    out.state=WordHashHeapSchedule.erase oldStart oldCap newStart newCap state oldHash newHash key ∧
    out.work=76+out.eraseWork ∧ out.putCalls=0 ∧ out.eraseCalls=2 := by
  let first:=WordHashWordErase.execute oldStart oldCap state.oldHead state.oldCount oldHash
    (WordHashWordErase.entry (oldState state) (word width (oldHash key).val) state.oldCount key (word width 0))
  have hfirst:=WordHashWordErase.refinement oldStart oldCap state.oldHead state.oldCount
    (WordHashWordErase.entry (oldState state) (word width (oldHash key).val) state.oldCount key (word width 0)) oldHash old hr.1 rfl ho
  have hf:=WordHashHeapFrame.erase_frame oldStart oldCap (oldState state) oldHash key (by omega)
  have hf' : WordHashHeapFrame.Keeps oldStart oldCap state.memory first.bank.memory := by
    dsimp only [first]
    rw [hfirst.1]
    exact hf
  have hv:=WordHashHeapMigration.install_old_view oldStart oldCap newStart newCap state first.bank hf' (by omega) hs
  have hnew:=congrArg WordHashLazyMigration.Banks.new hv
  have hrep : WordHashLazyAPI.Rep newHash newCap new (WordHashHeapPut.view newStart newCap (newState (installOld state first.bank))) := by
    change WordHashLazyAPI.Rep newHash newCap new (view oldStart oldCap newStart newCap (installOld state first.bank)).new
    rw [hnew]
    exact hr.2.1
  have hsecond:=WordHashWordErase.refinement newStart newCap (installOld state first.bank).newHead (installOld state first.bank).newCount
    (WordHashWordErase.entry (newState (installOld state first.bank)) (word width (newHash key).val) (installOld state first.bank).newCount key (word width 0)) newHash new hrep rfl hn
  dsimp only
  dsimp only [erase]
  refine ⟨?_,by omega,rfl,rfl⟩
  rw [hsecond.1]
  dsimp only [first] at ⊢
  rw [hfirst.1]
  rfl

theorem correct {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let out:=erase oldStart oldCap newStart newCap state oldHash newHash key
    ∃ changedOld changedNew,WordHashLazyMigration.Rep oldHash newHash oldCap newCap changedOld changedNew
        (view oldStart oldCap newStart newCap out.state) ∧
      WordHashMigration.unionView changedOld changedNew=CertificateCellMap.put (WordHashMigration.unionView old new) key.val none ∧
      out.state.oldCount.val≤state.oldCount.val ∧ out.state.newCount.val≤state.newCount.val := by
  have he:=(refinement oldStart oldCap newStart newCap state oldHash newHash old new key hr ho hn hs).1
  have hv:=WordHashHeapSchedule.erase_refinement oldStart oldCap newStart newCap state oldHash newHash key (by omega) (by omega) hs
  obtain ⟨changedOld,changedNew,hrep,hmap,hold,hnew⟩:=WordHashLazySchedule.erase_admitted oldCap newCap oldCap newCap
    oldHash newHash old new (view oldStart oldCap newStart newCap state) hr key
  rw [←hv,←he] at hrep hold hnew
  exact ⟨changedOld,changedNew,hrep,hmap,hold,hnew⟩

-- Calls (4), finite counter literal (2), return (8), and sequencing (2).
def scheduledErase {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key : Word width) : WordHashWordMigrationBatch.Outcome width :=
  let edited:=erase oldStart oldCap newStart newCap state oldHash newHash key
  let migrated:=WordHashWordMigrationBatch.execute oldStart oldCap newStart newCap oldHash newHash (word width 4) edited.state
  ⟨migrated.state,16+edited.work+migrated.work,1+max edited.frames migrated.frames,
    edited.putWork+migrated.putWork,edited.eraseWork+migrated.eraseWork,edited.eraseVisits+migrated.eraseVisits,
    edited.putCalls+migrated.putCalls,edited.eraseCalls+migrated.eraseCalls,migrated.transfers,
    max edited.frames migrated.peakBankFrames⟩

theorem scheduled_refinement {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let out:=scheduledErase oldStart oldCap newStart newCap state oldHash newHash key
    (out.state,out.transfers)=WordHashHeapSchedule.scheduledErase oldStart oldCap newStart newCap state oldHash newHash key ∧
    out.transfers≤4 ∧ out.work≤100+432*out.transfers+out.putWork+out.eraseWork ∧
    out.putCalls≤out.transfers ∧ out.eraseCalls≤2+out.transfers ∧
    out.frames≤out.transfers+2+out.peakBankFrames := by
  obtain ⟨changedOld,changedNew,hrep,_,_,_⟩:=correct oldStart oldCap newStart newCap state oldHash newHash old new key hr ho hn hs
  have he:=refinement oldStart oldCap newStart newCap state oldHash newHash old new key hr ho hn hs
  have hfour:=word_value width 4 (by have h:=hr.1.width_bound;omega)
  have hb:=WordHashWordMigrationBatch.refinement oldStart oldCap newStart newCap oldHash newHash (word width 4)
    (erase oldStart oldCap newStart newCap state oldHash newHash key).state changedOld changedNew hrep ho hn hs
  dsimp only at hb
  rw [hfour] at hb
  dsimp only [scheduledErase]
  refine ⟨?_,hb.2.2.1,?_,?_,?_,?_⟩
  · rw [hb.1,he.1]
    rfl
  · have h:=hb.2.1
    have h':=he.2.1
    change 16+(erase oldStart oldCap newStart newCap state oldHash newHash key).work+_≤_
    have hp : (erase oldStart oldCap newStart newCap state oldHash newHash key).putWork=0 :=rfl
    rw [hp]
    omega
  · have h:=hb.2.2.2.1
    have h':=he.2.2.1
    omega
  · have h:=hb.2.2.2.2.1
    have h':=he.2.2.2
    omega
  · have h:=hb.2.2.2.2.2
    omega

theorem scheduled_correct {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (slack : 4*(state.oldCount.val+state.newCount.val)+state.oldCount.val≤4*newCap)
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let out:=scheduledErase oldStart oldCap newStart newCap state oldHash newHash key
    ∃ changedOld changedNew,WordHashLazyMigration.Rep oldHash newHash oldCap newCap changedOld changedNew
        (view oldStart oldCap newStart newCap out.state) ∧
      WordHashMigration.unionView changedOld changedNew=CertificateCellMap.put (WordHashMigration.unionView old new) key.val none ∧
      4*(out.state.oldCount.val+out.state.newCount.val)+out.state.oldCount.val≤4*newCap ∧ out.transfers≤4 := by
  have he:=(scheduled_refinement oldStart oldCap newStart newCap state oldHash newHash old new key hr ho hn hs).1
  have hstate:=congrArg Prod.fst he
  have hcalls:=congrArg Prod.snd he
  dsimp only at hstate hcalls
  dsimp only
  rw [hstate,hcalls]
  exact WordHashHeapSchedule.scheduled_erase_correct oldStart oldCap newStart newCap state oldHash newHash old new hr key slack (by omega) (by omega) hs

end DynamicLexBFS.WordHashWordEraseSchedule
