module
public import WordHashWordTransfer

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordMigrationBatch
open WordHashLookupPacket
open WordHashHeapMigration (State view)

structure Outcome (width : Nat) where
  state : State width
  work : Nat
  frames : Nat
  putWork : Nat
  eraseWork : Nat
  eraseVisits : Nat
  putCalls : Nat
  eraseCalls : Nat
  transfers : Nat
  peakBankFrames : Nat

def execute {width : Nat} (oldStart oldCap newStart newCap : Nat)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (remaining : Word width) (state : State width) : Outcome width :=
  if hz : remaining.val=0 then ⟨state,4,1,0,0,0,0,0,0,0⟩ else
    if state.oldCount.val=0 then ⟨state,8,1,0,0,0,0,0,0,0⟩ else
      let stepped:=WordHashWordTransfer.execute oldStart oldCap newStart newCap state oldHash newHash
      let tail:=execute oldStart oldCap newStart newCap oldHash newHash (word width (remaining.val-1)) stepped.state
      ⟨tail.state,8+stepped.work+5+2+tail.work+1,1+max stepped.frames tail.frames,
        stepped.putWork+tail.putWork,stepped.eraseWork+tail.eraseWork,stepped.eraseVisits+tail.eraseVisits,
        stepped.putCalls+tail.putCalls,stepped.eraseCalls+tail.eraseCalls,tail.transfers+1,max stepped.frames tail.peakBankFrames⟩
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)]
  omega

theorem refinement {width : Nat} (oldStart oldCap newStart newCap : Nat)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (remaining : Word width) (state : State width) (old new : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let out:=execute oldStart oldCap newStart newCap oldHash newHash remaining state
    (out.state,out.transfers)=WordHashHeapMigration.run oldStart oldCap newStart newCap oldHash newHash remaining.val state ∧
    out.work≤432*out.transfers+8+out.putWork+out.eraseWork ∧ out.transfers≤remaining.val ∧
    out.putCalls≤out.transfers ∧ out.eraseCalls≤out.transfers ∧ out.frames≤out.transfers+1+out.peakBankFrames := by
  generalize heq : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state old new with
  | ind n ih =>
    subst n
    dsimp only
    by_cases hz : remaining.val=0
    · rw [execute,dite_eq_left hz]
      simp only [hz,WordHashHeapMigration.run]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega
    · have hv:=word_value width (remaining.val-1) (by have h:=remaining.isLt;omega)
      have href:=congrArg (fun n=>WordHashHeapMigration.run oldStart oldCap newStart newCap oldHash newHash n state)
        (show remaining.val=(remaining.val-1)+1 by omega)
      rw [execute,dite_eq_right hz]
      by_cases he : state.oldCount.val=0
      · simp only [he,ite_true,href,WordHashHeapMigration.run]
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega
      · simp only [he,ite_false]
        have hstep:=WordHashWordTransfer.refinement oldStart oldCap newStart newCap state oldHash newHash old new hr ho hn hs
        obtain ⟨changedOld,changedNew,hrep,_⟩:=WordHashWordTransfer.preserves oldStart oldCap newStart newCap state oldHash newHash old new hr ho hn hs
        have ht:=ih (remaining.val-1) (by omega) (word width (remaining.val-1))
          (WordHashWordTransfer.execute oldStart oldCap newStart newCap state oldHash newHash).state changedOld changedNew hrep hv
        dsimp only at ht
        refine ⟨?_,?_,?_,?_,?_,?_⟩
        · simp only [href,WordHashHeapMigration.run,he,ite_false,←hstep.1]
          exact congrArg (fun pair : State width × Nat=>(pair.1,pair.2+1)) ht.1
        · have h:=ht.2.1
          have h':=hstep.2.1
          omega
        · have h:=ht.2.2.1
          omega
        · have h:=ht.2.2.2.1
          have h':=hstep.2.2.1
          omega
        · have h:=ht.2.2.2.2.1
          have h':=hstep.2.2.2
          omega
        · have h:=ht.2.2.2.2.2
          omega

theorem correct {width : Nat} (oldStart oldCap newStart newCap : Nat)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (remaining : Word width) (state : State width) (old new : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (fits : state.oldCount.val+state.newCount.val≤newCap)
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let out:=execute oldStart oldCap newStart newCap oldHash newHash remaining state
    ∃ changedOld changedNew,WordHashLazyMigration.Rep oldHash newHash oldCap newCap changedOld changedNew
        (view oldStart oldCap newStart newCap out.state) ∧
      WordHashMigration.unionView changedOld changedNew=WordHashMigration.unionView old new ∧
      out.state.oldCount.val=state.oldCount.val-remaining.val ∧ out.transfers=min remaining.val state.oldCount.val ∧
      out.state.oldCount.val+out.state.newCount.val=state.oldCount.val+state.newCount.val := by
  have he:=(refinement oldStart oldCap newStart newCap oldHash newHash remaining state old new hr ho hn hs).1
  have hstate:=congrArg Prod.fst he
  have hcalls:=congrArg Prod.snd he
  dsimp only at hstate hcalls
  dsimp only
  rw [hstate,hcalls]
  exact WordHashHeapMigration.batch_correct oldStart oldCap newStart newCap remaining.val state oldHash newHash old new hr fits (by omega) (by omega) hs

structure ScheduledOutcome (width : Nat) where
  result : Outcome width
  accepted : Bool

def scheduledPut {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key value : Word width) : ScheduledOutcome width :=
  let edited:=WordHashWordDual.put oldStart oldCap newStart newCap state oldHash newHash key value
  if edited.accepted then
    let migrated:=execute oldStart oldCap newStart newCap oldHash newHash (word width 4) edited.state
    ⟨⟨migrated.state,20+edited.work+migrated.work,1+max edited.frames migrated.frames,
      edited.putWork+migrated.putWork,edited.eraseWork+migrated.eraseWork,edited.eraseVisits+migrated.eraseVisits,
      edited.putCalls+migrated.putCalls,edited.eraseCalls+migrated.eraseCalls,migrated.transfers,
      max edited.frames migrated.peakBankFrames⟩,true⟩
  else ⟨⟨edited.state,14+edited.work,1+edited.frames,edited.putWork,edited.eraseWork,edited.eraseVisits,
    edited.putCalls,edited.eraseCalls,0,edited.frames⟩,false⟩

theorem scheduled_put_refinement {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width)) (key value : Word width)
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (active : 0<state.oldCount.val)
    (slack : 4*(state.oldCount.val+state.newCount.val)+state.oldCount.val≤4*newCap)
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let out:=scheduledPut oldStart oldCap newStart newCap state oldHash newHash key value
    (out.accepted,out.result.state,out.result.transfers)=WordHashHeapSchedule.scheduledPut oldStart oldCap newStart newCap state oldHash newHash key value ∧
    out.accepted=true ∧ out.result.transfers≤4 ∧
    out.result.work≤160+432*out.result.transfers+out.result.putWork+out.result.eraseWork ∧
    out.result.putCalls≤1+out.result.transfers ∧ out.result.eraseCalls≤1+out.result.transfers ∧
    out.result.frames≤out.result.transfers+2+out.result.peakBankFrames := by
  have hl:=(WordHashLazyAPI.layout newCap newHash new (view oldStart oldCap newStart newCap state).new hr.2.1).1
  change state.newCount.val=new.length at hl
  have room : new.length<newCap := by omega
  obtain ⟨changedOld,changedNew,hrep,haccepted,_,_,_⟩:=WordHashWordDual.put_correct
    oldStart oldCap newStart newCap state oldHash newHash old new key value hr room ho hn hs
  have he:=WordHashWordDual.put_refinement oldStart oldCap newStart newCap state oldHash newHash old new hr key value ho hn hs
  have hfour:=word_value width 4 (by have h:=hr.1.width_bound;omega)
  have hb:=refinement oldStart oldCap newStart newCap oldHash newHash (word width 4)
    (WordHashWordDual.put oldStart oldCap newStart newCap state oldHash newHash key value).state changedOld changedNew hrep ho hn hs
  dsimp only at hb
  rw [hfour] at hb
  dsimp only
  simp only [scheduledPut,haccepted,ite_true]
  refine ⟨?_,True.intro,hb.2.2.1,?_,?_,?_,?_⟩
  · have hreply:=congrArg Prod.fst he.1
    have hstate:=congrArg Prod.snd he.1
    unfold WordHashHeapSchedule.scheduledPut
    dsimp only at hreply hstate ⊢
    rw [←hreply,haccepted]
    simp only [ite_true,←hstate]
    exact congrArg (fun pair : State width × Nat=>(true,pair.1,pair.2)) hb.1
  · have h:=hb.2.1
    have h':=he.2.1
    omega
  · have h:=hb.2.2.2.1
    have h':=he.2.2.1
    omega
  · have h:=hb.2.2.2.2.1
    have h':=he.2.2.2
    omega
  · have h:=hb.2.2.2.2.2
    omega

theorem scheduled_put_correct {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width)) (key value : Word width)
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (active : 0<state.oldCount.val)
    (slack : 4*(state.oldCount.val+state.newCount.val)+state.oldCount.val≤4*newCap)
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let out:=scheduledPut oldStart oldCap newStart newCap state oldHash newHash key value
    ∃ changedOld changedNew,WordHashLazyMigration.Rep oldHash newHash oldCap newCap changedOld changedNew
        (view oldStart oldCap newStart newCap out.result.state) ∧
      WordHashMigration.unionView changedOld changedNew=CertificateCellMap.put (WordHashMigration.unionView old new) key.val (some value.val) ∧
      4*(out.result.state.oldCount.val+out.result.state.newCount.val)+out.result.state.oldCount.val≤4*newCap ∧ out.result.transfers≤4 := by
  have he:=(scheduled_put_refinement oldStart oldCap newStart newCap state oldHash newHash old new key value hr active slack ho hn hs).1
  have hstate:=congrArg (fun result=>result.2.1) he
  have hcalls:=congrArg (fun result=>result.2.2) he
  dsimp only at hstate hcalls
  dsimp only
  rw [hstate,hcalls]
  exact WordHashHeapSchedule.scheduled_put_correct oldStart oldCap newStart newCap state oldHash newHash old new hr key value active slack (by omega) (by omega) hs

end DynamicLexBFS.WordHashWordMigrationBatch
