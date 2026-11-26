module
public import WordHashHeapFrame

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashHeapMigration
open WordHashLookupPacket
open WordHashHeapFrame (Keeps)

structure State (width : Nat) where
  memory : Word width → Word width
  oldHead : Word width
  oldCount : Word width
  newHead : Word width
  newCount : Word width

def oldState {width : Nat} (state : State width) : WordHashHeapPut.State width :=
  ⟨state.memory,state.oldHead,state.oldCount⟩

def newState {width : Nat} (state : State width) : WordHashHeapPut.State width :=
  ⟨state.memory,state.newHead,state.newCount⟩

def view {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width) : WordHashLazyMigration.Banks width :=
  ⟨WordHashHeapPut.view oldStart oldCap (oldState state),WordHashHeapPut.view newStart newCap (newState state)⟩

def installOld {width : Nat} (state : State width) (stored : WordHashHeapPut.State width) : State width :=
  {state with memory:=stored.memory,oldHead:=stored.headCount,oldCount:=stored.liveCount}

def installNew {width : Nat} (state : State width) (stored : WordHashHeapPut.State width) : State width :=
  {state with memory:=stored.memory,newHead:=stored.headCount,newCount:=stored.liveCount}

theorem install_old_view {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (stored : WordHashHeapPut.State width) (hf : Keeps oldStart oldCap state.memory stored.memory)
    (hw : newStart+7*newCap≤2^width) (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    view oldStart oldCap newStart newCap (installOld state stored)=
      ⟨WordHashHeapPut.view oldStart oldCap stored,(view oldStart oldCap newStart newCap state).new⟩ := by
  have he:=WordHashHeapFrame.other_bank_image oldStart oldCap newStart newCap state.memory stored.memory state.newHead state.newCount hf hw hs
  unfold view WordHashHeapPut.view oldState newState installOld
  rw [he]

theorem install_new_view {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (stored : WordHashHeapPut.State width) (hf : Keeps newStart newCap state.memory stored.memory)
    (hw : oldStart+7*oldCap≤2^width) (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    view oldStart oldCap newStart newCap (installNew state stored)=
      ⟨(view oldStart oldCap newStart newCap state).old,WordHashHeapPut.view newStart newCap stored⟩ := by
  have he:=WordHashHeapFrame.other_bank_image newStart newCap oldStart oldCap state.memory stored.memory state.oldHead state.oldCount hf hw (hs.elim Or.inr Or.inl)
  unfold view WordHashHeapPut.view oldState newState installNew
  rw [he]

def transfer {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) : State width :=
  match WordHashHeapUnlink.load oldStart oldCap (oldState state) state.oldCount with
  | none => state
  | some node =>
    match WordHashHeapPut.put newStart newCap (newState state) newHash node.key node.value with
    | none => state
    | some placed =>
      let both:=installNew state placed
      installOld both (WordHashHeapErase.erase oldStart oldCap (oldState both) oldHash node.key)

theorem accepted_transfer_view {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (key value : Word width) (placed : WordHashHeapPut.State width)
    (hp : WordHashHeapPut.put newStart newCap (newState state) newHash key value=some placed)
    (ho : oldStart+7*oldCap≤2^width) (hn : newStart+7*newCap≤2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let both:=installNew state placed
    view oldStart oldCap newStart newCap
      (installOld both (WordHashHeapErase.erase oldStart oldCap (oldState both) oldHash key))=
        ⟨WordHashLazyErase.erase (view oldStart oldCap newStart newCap state).old oldHash key,
          WordHashHeapPut.view newStart newCap placed⟩ := by
  have hf:=WordHashHeapFrame.put_frame newStart newCap (newState state) placed newHash key value hn hp
  have hnew:=install_new_view oldStart oldCap newStart newCap state placed hf ho hs
  have hsource : WordHashHeapPut.view oldStart oldCap (oldState (installNew state placed))=
      (view oldStart oldCap newStart newCap state).old :=congrArg WordHashLazyMigration.Banks.old hnew
  have htarget : (view oldStart oldCap newStart newCap (installNew state placed)).new=
      WordHashHeapPut.view newStart newCap placed :=congrArg WordHashLazyMigration.Banks.new hnew
  have he:=WordHashHeapFrame.erase_frame oldStart oldCap (oldState (installNew state placed)) oldHash key ho
  change view oldStart oldCap newStart newCap (installOld (installNew state placed)
      (WordHashHeapErase.erase oldStart oldCap (oldState (installNew state placed)) oldHash key))=_
  rw [install_old_view oldStart oldCap newStart newCap _ _ he hn hs,
    WordHashHeapErase.erase_refinement oldStart oldCap _ oldHash key ho,hsource,htarget]

theorem transfer_refinement {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (ho : oldStart+7*oldCap≤2^width) (hn : newStart+7*newCap≤2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    view oldStart oldCap newStart newCap (transfer oldStart oldCap newStart newCap state oldHash newHash)=
      WordHashLazyMigration.transfer oldHash newHash (view oldStart oldCap newStart newCap state) := by
  have hl : WordHashHeapUnlink.load oldStart oldCap (oldState state) state.oldCount=
      WordHashLazyBank.load (view oldStart oldCap newStart newCap state).old (view oldStart oldCap newStart newCap state).old.count :=
    WordHashHeapUnlink.load_refinement oldStart oldCap (oldState state) state.oldCount
  unfold transfer WordHashLazyMigration.transfer
  rw [hl]
  cases hr : WordHashLazyBank.load (view oldStart oldCap newStart newCap state).old (view oldStart oldCap newStart newCap state).old.count with
  | none => rfl
  | some node =>
    simp only []
    have hp:=WordHashHeapPut.put_refinement newStart newCap (newState state) newHash node.key node.value hn
    cases hput : WordHashHeapPut.put newStart newCap (newState state) newHash node.key node.value with
    | none =>
      rw [hput] at hp
      have he : WordHashLazyAPI.put (view oldStart oldCap newStart newCap state).new newHash node.key node.value=none :=hp.symm
      rw [he]
    | some placed =>
      rw [hput] at hp
      have he : WordHashLazyAPI.put (view oldStart oldCap newStart newCap state).new newHash node.key node.value=
          some (WordHashHeapPut.view newStart newCap placed) :=hp.symm
      rw [he]
      exact accepted_transfer_view oldStart oldCap newStart newCap state oldHash newHash node.key node.value placed hput ho hn hs

def run {width : Nat} (oldStart oldCap newStart newCap : Nat) (oldHash : Word width → Fin oldCap)
    (newHash : Word width → Fin newCap) : Nat → State width → State width × Nat
  | 0,state => (state,0)
  | fuel+1,state =>
    if state.oldCount.val=0 then (state,0) else
      let tail:=run oldStart oldCap newStart newCap oldHash newHash fuel
        (transfer oldStart oldCap newStart newCap state oldHash newHash)
      (tail.1,tail.2+1)

theorem run_refinement {width : Nat} (oldStart oldCap newStart newCap fuel : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (ho : oldStart+7*oldCap≤2^width) (hn : newStart+7*newCap≤2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    (view oldStart oldCap newStart newCap (run oldStart oldCap newStart newCap oldHash newHash fuel state).1,
      (run oldStart oldCap newStart newCap oldHash newHash fuel state).2)=
        WordHashLazyMigration.run oldHash newHash fuel (view oldStart oldCap newStart newCap state) := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    have hc : (view oldStart oldCap newStart newCap state).old.count=state.oldCount := rfl
    simp only [run,WordHashLazyMigration.run,hc]
    by_cases hz : state.oldCount.val=0
    · simp only [ite_eq_left hz]
    · simp only [ite_eq_right hz]
      have ht:=ih (transfer oldStart oldCap newStart newCap state oldHash newHash)
      rw [transfer_refinement oldStart oldCap newStart newCap state oldHash newHash ho hn hs] at ht
      have hv:=congrArg Prod.fst ht
      have hnsteps:=congrArg Prod.snd ht
      dsimp only at hv hnsteps
      rw [hv,hnsteps]

theorem batch_correct {width : Nat} (oldStart oldCap newStart newCap fuel : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (fits : state.oldCount.val+state.newCount.val≤newCap)
    (ho : oldStart+7*oldCap≤2^width) (hn : newStart+7*newCap≤2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let result:=run oldStart oldCap newStart newCap oldHash newHash fuel state
    ∃ changedOld changedNew,WordHashLazyMigration.Rep oldHash newHash oldCap newCap changedOld changedNew
        (view oldStart oldCap newStart newCap result.1) ∧
      WordHashMigration.unionView changedOld changedNew=WordHashMigration.unionView old new ∧
      result.1.oldCount.val=state.oldCount.val-fuel ∧ result.2=min fuel state.oldCount.val ∧
      result.1.oldCount.val+result.1.newCount.val=state.oldCount.val+state.newCount.val := by
  obtain ⟨changedOld,changedNew,hrep,hmap,hcount,hcalls,htotal⟩:=WordHashLazyMigration.batch_correct
    oldCap newCap oldCap newCap fuel oldHash newHash old new (view oldStart oldCap newStart newCap state) hr fits
  have he:=run_refinement oldStart oldCap newStart newCap fuel state oldHash newHash ho hn hs
  have hv:=congrArg Prod.fst he
  have hc:=congrArg Prod.snd he
  rw [←hv] at hrep hcount htotal
  rw [←hc] at hcalls
  exact ⟨changedOld,changedNew,hrep,hmap,hcount,hcalls,htotal⟩

end DynamicLexBFS.WordHashHeapMigration
