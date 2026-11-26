module
public import WordHashWordErase

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordDual
open WordHashLookupPacket WordHashWordProgram WordHashWordFields
open WordHashHeapMigration (State oldState newState view installNew installOld)

structure Outcome (width : Nat) where
  state : State width
  accepted : Bool
  work : Nat
  frames : Nat
  putWork : Nat
  eraseWork : Nat
  eraseVisits : Nat
  putCalls : Nat
  eraseCalls : Nat

theorem accepted_state {width : Nat} (out : WordHashWordLookupLoop.Outcome width) (bank : WordHashHeapPut.State width)
    (ha : WordHashWordPut.value out=some bank) : WordHashWordInsert.result out.machine=bank := by
  unfold WordHashWordPut.value at ha
  split at ha
  · cases ha
  · exact Option.some.inj ha

theorem source_rep_after_put {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old : List (WordHashGlobalBuild.Entry width)) (key value : Word width) (placed : WordHashHeapPut.State width)
    (hr : WordHashLazyAPI.Rep oldHash oldCap old (WordHashHeapPut.view oldStart oldCap (oldState state)))
    (hp : WordHashHeapPut.put newStart newCap (newState state) newHash key value=some placed)
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    WordHashLazyAPI.Rep oldHash oldCap old (WordHashHeapPut.view oldStart oldCap (oldState (installNew state placed))) := by
  have hf:=WordHashHeapFrame.put_frame newStart newCap (newState state) placed newHash key value (by omega) hp
  have hv:=WordHashHeapMigration.install_new_view oldStart oldCap newStart newCap state placed hf (by omega) hs
  have he:=congrArg WordHashLazyMigration.Banks.old hv
  change WordHashLazyAPI.Rep oldHash oldCap old (view oldStart oldCap newStart newCap (installNew state placed)).old
  rw [he]
  exact hr

-- Metadata/entry/call (30); acceptance flag test (4); installs/return counters charged below.
def put {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key value : Word width) : Outcome width :=
  let placed:=WordHashWordPut.execute (environment width newStart newCap state.newHead state.newCount) value
    (WordHashWordErase.entry (newState state) (word width (newHash key).val) state.newCount key (word width 0))
  let common:=30+placed.work+4
  match WordHashWordPut.value placed with
  | none => ⟨{state with memory:=placed.machine.memory},false,common+8,1+placed.frames,placed.work,0,0,1,0⟩
  | some bank =>
    let both:=installNew state bank
    let erased:=WordHashWordErase.execute oldStart oldCap both.oldHead both.oldCount oldHash
      (WordHashWordErase.entry (oldState both) (word width (oldHash key).val) both.oldCount key (word width 0))
    ⟨installOld both erased.bank,true,common+4+30+erased.work+4+8,1+max placed.frames erased.frames,
      placed.work,erased.work,erased.visits,1,1⟩

theorem put_refinement {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (key value : Word width) (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let out:=put oldStart oldCap newStart newCap state oldHash newHash key value
    (out.accepted,out.state)=WordHashHeapSchedule.put oldStart oldCap newStart newCap state oldHash newHash key value ∧
    out.work≤128+out.putWork+out.eraseWork ∧ out.putCalls=1 ∧ out.eraseCalls≤1 := by
  let input:=WordHashWordErase.entry (newState state) (word width (newHash key).val) state.newCount key (word width 0)
  have hp:=WordHashWordPut.refinement newStart newCap state.newHead state.newCount value input newHash new hr.2.1 rfl hn
  dsimp only at hp ⊢
  dsimp only [put]
  generalize he : WordHashWordPut.execute (environment width newStart newCap state.newHead state.newCount) value input=placed at hp ⊢
  cases ha : WordHashWordPut.value placed with
  | none =>
    have hput : WordHashHeapPut.put newStart newCap (newState state) newHash key value=none :=hp.1.symm.trans ha
    have hreject : WordHashWordPut.value (WordHashWordPut.execute (environment width newStart newCap state.newHead state.newCount) value input)=none :=by
      rw [he];exact ha
    have hm:=WordHashWordPut.reject_preserves newStart newCap state.newHead state.newCount value input newHash new hr.2.1 rfl hn hreject
    rw [he] at hm
    have hmem:=congrArg WordHashHeapPut.State.memory hm
    dsimp only [WordHashWordInsert.result,WordHashWordErase.entry,input,newState] at hmem
    simp only [WordHashHeapSchedule.put,hput,hmem]
    exact ⟨True.intro,by omega,True.intro,by decide⟩
  | some bank =>
    have hput : WordHashHeapPut.put newStart newCap (newState state) newHash key value=some bank :=hp.1.symm.trans ha
    have hold:=source_rep_after_put oldStart oldCap newStart newCap state oldHash newHash old key value bank hr.1 hput ho hn hs
    let both:=installNew state bank
    have herase:=WordHashWordErase.refinement oldStart oldCap both.oldHead both.oldCount
      (WordHashWordErase.entry (oldState both) (word width (oldHash key).val) both.oldCount key (word width 0))
      oldHash old hold rfl ho
    dsimp only at herase
    simp only [WordHashHeapSchedule.put,hput]
    refine ⟨?_,by omega,True.intro,by decide⟩
    rw [herase.1]
    rfl

theorem put_correct {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width)) (key value : Word width)
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (room : new.length<newCap)
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let out:=put oldStart oldCap newStart newCap state oldHash newHash key value
    ∃ changedOld changedNew,WordHashLazyMigration.Rep oldHash newHash oldCap newCap changedOld changedNew
        (view oldStart oldCap newStart newCap out.state) ∧ out.accepted=true ∧
      WordHashMigration.unionView changedOld changedNew=CertificateCellMap.put (WordHashMigration.unionView old new) key.val (some value.val) ∧
      out.state.oldCount.val≤state.oldCount.val ∧
      out.state.oldCount.val+out.state.newCount.val≤state.oldCount.val+state.newCount.val+1 := by
  have he:=(put_refinement oldStart oldCap newStart newCap state oldHash newHash old new hr key value ho hn hs).1
  have hp:=WordHashHeapSchedule.put_refinement oldStart oldCap newStart newCap state oldHash newHash key value (by omega) (by omega) hs
  have ha : ((put oldStart oldCap newStart newCap state oldHash newHash key value).accepted,
      view oldStart oldCap newStart newCap (put oldStart oldCap newStart newCap state oldHash newHash key value).state)=
        WordHashLazySchedule.put oldHash newHash (view oldStart oldCap newStart newCap state) key value := by
    rw [←hp,←he]
  obtain ⟨changedOld,changedNew,hrep,hreply,hmap,hold,htotal⟩:=WordHashLazySchedule.put_admitted oldCap newCap oldCap newCap
    oldHash newHash old new (view oldStart oldCap newStart newCap state) hr key value room
  have hstate:=congrArg Prod.snd ha
  have hflag:=congrArg Prod.fst ha
  rw [←hstate] at hrep hold htotal
  rw [←hflag] at hreply
  exact ⟨changedOld,changedNew,hrep,hreply,hmap,hold,htotal⟩

end DynamicLexBFS.WordHashWordDual
