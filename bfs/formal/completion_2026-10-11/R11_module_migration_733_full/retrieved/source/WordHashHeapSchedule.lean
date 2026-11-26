module
public import WordHashHeapMigration

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashHeapSchedule
open WordHashLookupPacket
open WordHashHeapMigration (State oldState newState view installOld installNew)

def put {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key value : Word width) : Bool × State width :=
  match WordHashHeapPut.put newStart newCap (newState state) newHash key value with
  | none => (false,state)
  | some placed =>
    let both:=installNew state placed
    (true,installOld both (WordHashHeapErase.erase oldStart oldCap (oldState both) oldHash key))

theorem put_refinement {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key value : Word width)
    (ho : oldStart+7*oldCap≤2^width) (hn : newStart+7*newCap≤2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    ((put oldStart oldCap newStart newCap state oldHash newHash key value).1,
      view oldStart oldCap newStart newCap (put oldStart oldCap newStart newCap state oldHash newHash key value).2)=
        WordHashLazySchedule.put oldHash newHash (view oldStart oldCap newStart newCap state) key value := by
  have hp:=WordHashHeapPut.put_refinement newStart newCap (newState state) newHash key value hn
  unfold put WordHashLazySchedule.put
  cases hr : WordHashHeapPut.put newStart newCap (newState state) newHash key value with
  | none =>
    rw [hr] at hp
    have he : WordHashLazyAPI.put (view oldStart oldCap newStart newCap state).new newHash key value=none :=hp.symm
    rw [he]
  | some placed =>
    rw [hr] at hp
    have he : WordHashLazyAPI.put (view oldStart oldCap newStart newCap state).new newHash key value=
        some (WordHashHeapPut.view newStart newCap placed) :=hp.symm
    rw [he]
    have hv:=WordHashHeapMigration.accepted_transfer_view oldStart oldCap newStart newCap state oldHash newHash key value placed hr ho hn hs
    exact congrArg (fun banks=>(true,banks)) hv

def erase {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key : Word width) : State width :=
  let removedOld:=WordHashHeapErase.erase oldStart oldCap (oldState state) oldHash key
  let both:=installOld state removedOld
  installNew both (WordHashHeapErase.erase newStart newCap (newState both) newHash key)

theorem erase_refinement {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key : Word width)
    (ho : oldStart+7*oldCap≤2^width) (hn : newStart+7*newCap≤2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    view oldStart oldCap newStart newCap (erase oldStart oldCap newStart newCap state oldHash newHash key)=
      WordHashLazySchedule.erase oldHash newHash (view oldStart oldCap newStart newCap state) key := by
  let removedOld:=WordHashHeapErase.erase oldStart oldCap (oldState state) oldHash key
  let both:=installOld state removedOld
  have hfirst:=WordHashHeapMigration.install_old_view oldStart oldCap newStart newCap state removedOld
    (WordHashHeapFrame.erase_frame oldStart oldCap (oldState state) oldHash key ho) hn hs
  have htarget : WordHashHeapPut.view newStart newCap (newState both)=(view oldStart oldCap newStart newCap state).new :=
    congrArg WordHashLazyMigration.Banks.new hfirst
  change view oldStart oldCap newStart newCap (installNew both (WordHashHeapErase.erase newStart newCap (newState both) newHash key))=_
  rw [WordHashHeapMigration.install_new_view oldStart oldCap newStart newCap both _
    (WordHashHeapFrame.erase_frame newStart newCap (newState both) newHash key hn) ho hs,
    WordHashHeapErase.erase_refinement newStart newCap (newState both) newHash key hn,htarget]
  have hsource : (view oldStart oldCap newStart newCap both).old=WordHashHeapPut.view oldStart oldCap removedOld :=
    congrArg WordHashLazyMigration.Banks.old hfirst
  rw [hsource,WordHashHeapErase.erase_refinement oldStart oldCap (oldState state) oldHash key ho]
  rfl

def scheduledPut {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key value : Word width) : Bool × State width × Nat :=
  let edited:=put oldStart oldCap newStart newCap state oldHash newHash key value
  if edited.1 then
    let migrated:=WordHashHeapMigration.run oldStart oldCap newStart newCap oldHash newHash 4 edited.2
    (true,migrated.1,migrated.2)
  else (false,state,0)

theorem scheduled_put_refinement {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key value : Word width)
    (ho : oldStart+7*oldCap≤2^width) (hn : newStart+7*newCap≤2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    ((scheduledPut oldStart oldCap newStart newCap state oldHash newHash key value).1,
      view oldStart oldCap newStart newCap (scheduledPut oldStart oldCap newStart newCap state oldHash newHash key value).2.1,
      (scheduledPut oldStart oldCap newStart newCap state oldHash newHash key value).2.2)=
        WordHashLazySchedule.scheduledPut oldHash newHash (view oldStart oldCap newStart newCap state) key value := by
  have hp:=put_refinement oldStart oldCap newStart newCap state oldHash newHash key value ho hn hs
  have hreply:=congrArg Prod.fst hp
  have hstate:=congrArg Prod.snd hp
  dsimp only at hreply hstate
  unfold scheduledPut WordHashLazySchedule.scheduledPut
  dsimp only
  rw [←hreply]
  by_cases hb : (put oldStart oldCap newStart newCap state oldHash newHash key value).1=true
  · simp only [ite_eq_left hb]
    have hm:=WordHashHeapMigration.run_refinement oldStart oldCap newStart newCap 4
      (put oldStart oldCap newStart newCap state oldHash newHash key value).2 oldHash newHash ho hn hs
    rw [hstate] at hm
    have hv:=congrArg Prod.fst hm
    have hc:=congrArg Prod.snd hm
    dsimp only at hv hc
    rw [hv,hc]
  · simp only [ite_eq_right hb]

def scheduledErase {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key : Word width) : State width × Nat :=
  WordHashHeapMigration.run oldStart oldCap newStart newCap oldHash newHash 4
    (erase oldStart oldCap newStart newCap state oldHash newHash key)

theorem scheduled_erase_refinement {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key : Word width)
    (ho : oldStart+7*oldCap≤2^width) (hn : newStart+7*newCap≤2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    (view oldStart oldCap newStart newCap (scheduledErase oldStart oldCap newStart newCap state oldHash newHash key).1,
      (scheduledErase oldStart oldCap newStart newCap state oldHash newHash key).2)=
        WordHashLazySchedule.scheduledErase oldHash newHash (view oldStart oldCap newStart newCap state) key := by
  have hm:=WordHashHeapMigration.run_refinement oldStart oldCap newStart newCap 4
    (erase oldStart oldCap newStart newCap state oldHash newHash key) oldHash newHash ho hn hs
  rw [erase_refinement oldStart oldCap newStart newCap state oldHash newHash key ho hn hs] at hm
  exact hm

theorem scheduled_put_correct {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (old new : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (key value : Word width) (active : 0<state.oldCount.val)
    (slack : 4*(state.oldCount.val+state.newCount.val)+state.oldCount.val≤4*newCap)
    (ho : oldStart+7*oldCap≤2^width) (hn : newStart+7*newCap≤2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let result:=scheduledPut oldStart oldCap newStart newCap state oldHash newHash key value
    ∃ changedOld changedNew,WordHashLazyMigration.Rep oldHash newHash oldCap newCap changedOld changedNew
        (view oldStart oldCap newStart newCap result.2.1) ∧
      WordHashMigration.unionView changedOld changedNew=CertificateCellMap.put (WordHashMigration.unionView old new) key.val (some value.val) ∧
      4*(result.2.1.oldCount.val+result.2.1.newCount.val)+result.2.1.oldCount.val≤4*newCap ∧ result.2.2≤4 := by
  obtain ⟨changedOld,changedNew,hrep,hmap,hslack,hcalls⟩:=WordHashLazySchedule.scheduled_put oldCap newCap oldCap newCap
    oldHash newHash old new (view oldStart oldCap newStart newCap state) hr key value active slack
  have he:=scheduled_put_refinement oldStart oldCap newStart newCap state oldHash newHash key value ho hn hs
  have hv:=congrArg (fun result=>result.2.1) he
  have hc:=congrArg (fun result=>result.2.2) he
  rw [←hv] at hrep hslack
  rw [←hc] at hcalls
  exact ⟨changedOld,changedNew,hrep,hmap,hslack,hcalls⟩

theorem scheduled_erase_correct {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (old new : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (key : Word width) (slack : 4*(state.oldCount.val+state.newCount.val)+state.oldCount.val≤4*newCap)
    (ho : oldStart+7*oldCap≤2^width) (hn : newStart+7*newCap≤2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let result:=scheduledErase oldStart oldCap newStart newCap state oldHash newHash key
    ∃ changedOld changedNew,WordHashLazyMigration.Rep oldHash newHash oldCap newCap changedOld changedNew
        (view oldStart oldCap newStart newCap result.1) ∧
      WordHashMigration.unionView changedOld changedNew=CertificateCellMap.put (WordHashMigration.unionView old new) key.val none ∧
      4*(result.1.oldCount.val+result.1.newCount.val)+result.1.oldCount.val≤4*newCap ∧ result.2≤4 := by
  obtain ⟨changedOld,changedNew,hrep,hmap,hslack,hcalls⟩:=WordHashLazySchedule.scheduled_erase oldCap newCap oldCap newCap
    oldHash newHash old new (view oldStart oldCap newStart newCap state) hr key slack
  have he:=scheduled_erase_refinement oldStart oldCap newStart newCap state oldHash newHash key ho hn hs
  have hv:=congrArg Prod.fst he
  have hc:=congrArg Prod.snd he
  rw [←hv] at hrep hslack
  rw [←hc] at hcalls
  exact ⟨changedOld,changedNew,hrep,hmap,hslack,hcalls⟩

end DynamicLexBFS.WordHashHeapSchedule
