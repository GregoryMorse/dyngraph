import WordHashWordTransfer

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
          rw [hv] at h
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

end DynamicLexBFS.WordHashWordMigrationBatch
