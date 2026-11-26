module
public import WordHashWordBatchSites

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordScheduleSites
open WordHashLookupPacket WordHashWordFields
open WordHashHeapMigration (State oldState newState installOld view)

def eraseEvents {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key : Word width) :
    List (WordHashWordEraseSites.Event width) :=
  let first:=WordHashWordErase.execute oldStart oldCap state.oldHead state.oldCount oldHash
    (WordHashWordErase.entry (oldState state) (word width (oldHash key).val) state.oldCount key (word width 0))
  let both:=installOld state first.bank
  WordHashWordEraseSites.events oldStart oldCap state.oldHead state.oldCount oldHash
    (WordHashWordErase.entry (oldState state) (word width (oldHash key).val) state.oldCount key (word width 0)) ++
  WordHashWordEraseSites.events newStart newCap both.newHead both.newCount newHash
    (WordHashWordErase.entry (newState both) (word width (newHash key).val) both.newCount key (word width 0))

theorem erase_work_length {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key : Word width) (hw : 7<2^width) :
    (WordHashWordEraseSchedule.erase oldStart oldCap newStart newCap state oldHash newHash key).work≤
      592+WordHashWordEraseSites.charge (eraseEvents oldStart oldCap newStart newCap state oldHash newHash key) ∧
    (eraseEvents oldStart oldCap newStart newCap state oldHash newHash key).length≤8 := by
  let first:=WordHashWordErase.execute oldStart oldCap state.oldHead state.oldCount oldHash
    (WordHashWordErase.entry (oldState state) (word width (oldHash key).val) state.oldCount key (word width 0))
  let both:=installOld state first.bank
  have hl:=WordHashWordEraseSites.work_covered oldStart oldCap state.oldHead state.oldCount oldHash
    (WordHashWordErase.entry (oldState state) (word width (oldHash key).val) state.oldCount key (word width 0)) hw
  have hr:=WordHashWordEraseSites.work_covered newStart newCap both.newHead both.newCount newHash
    (WordHashWordErase.entry (newState both) (word width (newHash key).val) both.newCount key (word width 0)) hw
  have nl:=WordHashWordEraseSites.events_length oldStart oldCap state.oldHead state.oldCount oldHash
    (WordHashWordErase.entry (oldState state) (word width (oldHash key).val) state.oldCount key (word width 0))
  have nr:=WordHashWordEraseSites.events_length newStart newCap both.newHead both.newCount newHash
    (WordHashWordErase.entry (newState both) (word width (newHash key).val) both.newCount key (word width 0))
  dsimp only [both,first] at hl hr nl nr
  dsimp only [WordHashWordEraseSchedule.erase,eraseEvents]
  rw [WordHashWordBatchSites.charge_append,List.length_append]
  exact ⟨by omega,by omega⟩

theorem erase_observed_sites {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    (eraseEvents oldStart oldCap newStart newCap state oldHash newHash key).map WordHashWordEraseSites.Event.site=
      WordHashWordEraseSites.planned oldStart oldCap (oldState state) oldHash key ++
      WordHashWordEraseSites.planned newStart newCap (newState state) newHash key := by
  let first:=WordHashWordErase.execute oldStart oldCap state.oldHead state.oldCount oldHash
    (WordHashWordErase.entry (oldState state) (word width (oldHash key).val) state.oldCount key (word width 0))
  let both:=installOld state first.bank
  have he:=WordHashWordErase.refinement oldStart oldCap state.oldHead state.oldCount
    (WordHashWordErase.entry (oldState state) (word width (oldHash key).val) state.oldCount key (word width 0)) oldHash old hr.1 rfl ho
  have hf : WordHashHeapFrame.Keeps oldStart oldCap state.memory first.bank.memory :=by
    dsimp only [first]
    rw [he.1]
    exact WordHashHeapFrame.erase_frame oldStart oldCap (oldState state) oldHash key (by omega)
  have hv:=congrArg WordHashLazyMigration.Banks.new
    (WordHashHeapMigration.install_old_view oldStart oldCap newStart newCap state first.bank hf (by omega) hs)
  dsimp only at hv
  have hrep : WordHashLazyAPI.Rep newHash newCap new (WordHashHeapPut.view newStart newCap (newState both)) :=by
    change WordHashLazyAPI.Rep newHash newCap new (view oldStart oldCap newStart newCap both).new
    rw [hv];exact hr.2.1
  have hl:=WordHashWordEraseSites.observed_sites oldStart oldCap state.oldHead state.oldCount oldHash old
    (WordHashWordErase.entry (oldState state) (word width (oldHash key).val) state.oldCount key (word width 0)) hr.1 rfl ho
  have hn':=WordHashWordEraseSites.observed_sites newStart newCap both.newHead both.newCount newHash new
    (WordHashWordErase.entry (newState both) (word width (newHash key).val) both.newCount key (word width 0)) hrep rfl hn
  have hp:=WordHashWordEraseSites.planned_view newStart newCap (newState both) (newState state) newHash key hv
  dsimp only [eraseEvents]
  rw [List.map_append]
  exact congr (congrArg List.append hl) (hn'.trans hp)

theorem erase_events_coupled {width : Nat} (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (WordHashGlobalBuild.Entry width)) (left right : State width) (key : Word width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : WordHashPairedSlots.Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    (eraseEvents oldStart oldCap newStart newCap left lo ln key).map WordHashWordEraseSites.Event.site=
      (eraseEvents oldStart oldCap newStart newCap right ro rn key).map WordHashWordEraseSites.Event.site := by
  rw [erase_observed_sites oldStart oldCap newStart newCap left lo ln ol nl key hl ho hn hs,
    erase_observed_sites oldStart oldCap newStart newCap right ro rn orr nr key hr ho hn hs]
  have hp:=WordHashWordEraseSites.planned_coupled oldStart oldStart oldCap (oldState left) (oldState right) lo ro ol orr key hl.1 hr.1 hc.1
  have hq:=WordHashWordEraseSites.planned_coupled newStart newStart newCap (newState left) (newState right) ln rn nl nr key hl.2.1 hr.2.1 hc.2
  rw [hp,hq]

def putEvents {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key value : Word width) :
    List (WordHashWordEraseSites.Event width) :=
  let edited:=WordHashWordDual.put oldStart oldCap newStart newCap state oldHash newHash key value
  if edited.accepted then
    WordHashWordDualSites.events oldStart oldCap newStart newCap state oldHash newHash key value ++
    WordHashWordBatchSites.events oldStart oldCap newStart newCap oldHash newHash (word width 4) edited.state
  else WordHashWordDualSites.events oldStart oldCap newStart newCap state oldHash newHash key value

theorem put_work_length {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key value : Word width) (hw : 7<2^width) :
    let out:=WordHashWordMigrationBatch.scheduledPut oldStart oldCap newStart newCap state oldHash newHash key value
    out.result.work≤416+560*out.result.transfers+WordHashWordEraseSites.charge (putEvents oldStart oldCap newStart newCap state oldHash newHash key value) ∧
    (putEvents oldStart oldCap newStart newCap state oldHash newHash key value).length≤5+5*out.result.transfers := by
  have he:=WordHashWordDualSites.work_covered oldStart oldCap newStart newCap state oldHash newHash key value hw
  have hl:=WordHashWordDualSites.events_length oldStart oldCap newStart newCap state oldHash newHash key value
  have hb:=WordHashWordBatchSites.work_and_length oldStart oldCap newStart newCap oldHash newHash (word width 4)
    (WordHashWordDual.put oldStart oldCap newStart newCap state oldHash newHash key value).state hw
  dsimp only at hb ⊢
  dsimp only [WordHashWordMigrationBatch.scheduledPut,putEvents]
  by_cases ha : (WordHashWordDual.put oldStart oldCap newStart newCap state oldHash newHash key value).accepted=true
  · simp only [ha,ite_true,WordHashWordBatchSites.charge_append,List.length_append]
    exact ⟨by have h:=hb.1;omega,by have h:=hb.2;omega⟩
  · simp only [ha,Bool.false_eq_true,ite_false]
    exact ⟨by omega,by omega⟩

theorem put_events_coupled {width : Nat} (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (WordHashGlobalBuild.Entry width)) (left right : State width) (key value : Word width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : WordHashPairedSlots.Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (room : nl.length<newCap)
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    (putEvents oldStart oldCap newStart newCap left lo ln key value).map WordHashWordEraseSites.Event.site=
      (putEvents oldStart oldCap newStart newCap right ro rn key value).map WordHashWordEraseSites.Event.site := by
  have lc : left.newCount.val=nl.length:=(WordHashLazyAPI.layout newCap ln nl (view oldStart oldCap newStart newCap left).new hl.2.1).1
  have rc : right.newCount.val=nr.length:=(WordHashLazyAPI.layout newCap rn nr (view oldStart oldCap newStart newCap right).new hr.2.1).1
  have heq : left.newCount.val=right.newCount.val:=hc.2.1
  have room' : nr.length<newCap:=by omega
  obtain ⟨cl,dl,hl',ha,_,_,_⟩:=WordHashWordDual.put_correct oldStart oldCap newStart newCap left lo ln ol nl key value hl room ho hn hs
  obtain ⟨cr,dr,hr',hb,_,_,_⟩:=WordHashWordDual.put_correct oldStart oldCap newStart newCap right ro rn orr nr key value hr room' ho hn hs
  have hp:=(WordHashWordPairedSlots.put_coupled oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right key value hl hr hc ho hn hs).2
  have hh:=WordHashWordDualSites.events_coupled oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right key value hl hr hc ho hn hs
  have ht:=WordHashWordBatchSites.events_coupled oldStart oldCap newStart newCap (word width 4) lo ro ln rn cl dl cr dr
    (WordHashWordDual.put oldStart oldCap newStart newCap left lo ln key value).state
    (WordHashWordDual.put oldStart oldCap newStart newCap right ro rn key value).state hl' hr' hp ho hn hs
  simp only [putEvents,ha,hb,ite_true,List.map_append]
  rw [hh,ht]

def scheduledEraseEvents {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key : Word width) :
    List (WordHashWordEraseSites.Event width) :=
  eraseEvents oldStart oldCap newStart newCap state oldHash newHash key ++
  WordHashWordBatchSites.events oldStart oldCap newStart newCap oldHash newHash (word width 4)
    (WordHashWordEraseSchedule.erase oldStart oldCap newStart newCap state oldHash newHash key).state

theorem scheduled_erase_work_length {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key : Word width) (hw : 7<2^width) :
    let out:=WordHashWordEraseSchedule.scheduledErase oldStart oldCap newStart newCap state oldHash newHash key
    out.work≤616+560*out.transfers+WordHashWordEraseSites.charge (scheduledEraseEvents oldStart oldCap newStart newCap state oldHash newHash key) ∧
    (scheduledEraseEvents oldStart oldCap newStart newCap state oldHash newHash key).length≤8+5*out.transfers := by
  have he:=erase_work_length oldStart oldCap newStart newCap state oldHash newHash key hw
  have hb:=WordHashWordBatchSites.work_and_length oldStart oldCap newStart newCap oldHash newHash (word width 4)
    (WordHashWordEraseSchedule.erase oldStart oldCap newStart newCap state oldHash newHash key).state hw
  dsimp only at hb ⊢
  dsimp only [WordHashWordEraseSchedule.scheduledErase,scheduledEraseEvents]
  rw [WordHashWordBatchSites.charge_append,List.length_append]
  exact ⟨by have h:=he.1;have h':=hb.1;omega,by have h:=he.2;have h':=hb.2;omega⟩

theorem scheduled_erase_events_coupled {width : Nat} (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (WordHashGlobalBuild.Entry width)) (left right : State width) (key : Word width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : WordHashPairedSlots.Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    (scheduledEraseEvents oldStart oldCap newStart newCap left lo ln key).map WordHashWordEraseSites.Event.site=
      (scheduledEraseEvents oldStart oldCap newStart newCap right ro rn key).map WordHashWordEraseSites.Event.site := by
  obtain ⟨cl,dl,hl',_,_,_⟩:=WordHashWordEraseSchedule.correct oldStart oldCap newStart newCap left lo ln ol nl key hl ho hn hs
  obtain ⟨cr,dr,hr',_,_,_⟩:=WordHashWordEraseSchedule.correct oldStart oldCap newStart newCap right ro rn orr nr key hr ho hn hs
  have hp:=WordHashWordPairedSlots.erase_coupled oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right key hl hr hc ho hn hs
  have hh:=erase_events_coupled oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right key hl hr hc ho hn hs
  have ht:=WordHashWordBatchSites.events_coupled oldStart oldCap newStart newCap (word width 4) lo ro ln rn cl dl cr dr
    (WordHashWordEraseSchedule.erase oldStart oldCap newStart newCap left lo ln key).state
    (WordHashWordEraseSchedule.erase oldStart oldCap newStart newCap right ro rn key).state hl' hr' hp ho hn hs
  simp only [scheduledEraseEvents,List.map_append]
  rw [hh,ht]

end DynamicLexBFS.WordHashWordScheduleSites
