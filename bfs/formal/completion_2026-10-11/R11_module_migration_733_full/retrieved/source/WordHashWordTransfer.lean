module
public import WordHashWordDual

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordTransfer
open WordHashLookupPacket WordHashWordProgram WordHashWordFields
open WordHashHeapMigration (State oldState newState view)

def tailInput {width : Nat} (state : State width) : Machine width :=
  let input:=WordHashWordErase.entry (oldState state) (word width 0) state.oldCount (word width 0) (word width 0)
  {input with packet:={input.packet with cursor:=state.oldCount}}

def missing : Test := .equal (.register .nodeTag) (.literal 0)

-- Metadata/ten-register/cursor copies and load call (32); remaining fields measure real bank calls.
def execute {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) : WordHashWordDual.Outcome width :=
  let loaded:=run (environment width oldStart oldCap state.oldHead state.oldCount) WordHashWordRecordLoad.loadCode (tailInput state)
  let checked:=test (environment width oldStart oldCap state.oldHead state.oldCount) loaded.1 missing
  let base:=32+loaded.2+checked.2+1
  if checked.1 then ⟨{state with memory:=loaded.1.memory},false,base+8,2,0,0,0,0,0⟩ else
    let afterRead : State width:={state with memory:=loaded.1.memory}
    let changed:=WordHashWordDual.put oldStart oldCap newStart newCap afterRead oldHash newHash loaded.1.packet.key loaded.1.packet.value
    ⟨changed.state,changed.accepted,base+4+changed.work+2+8,1+max 2 changed.frames,
      changed.putWork,changed.eraseWork,changed.eraseVisits,changed.putCalls,changed.eraseCalls⟩

theorem heap_transfer_step {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (node : WordHashLookupPacketExec.Record width)
    (hl : WordHashHeapBank.load state.memory oldStart oldCap state.oldCount state.oldCount=some node) :
    WordHashHeapMigration.transfer oldStart oldCap newStart newCap state oldHash newHash=
      (WordHashHeapSchedule.put oldStart oldCap newStart newCap state oldHash newHash node.key node.value).2 := by
  simp only [WordHashHeapMigration.transfer,WordHashHeapUnlink.load,oldState,hl,WordHashHeapSchedule.put]
  cases hp : WordHashHeapPut.put newStart newCap (newState state) newHash node.key node.value <;> rfl

theorem refinement {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let out:=execute oldStart oldCap newStart newCap state oldHash newHash
    out.state=WordHashHeapMigration.transfer oldStart oldCap newStart newCap state oldHash newHash ∧
    out.work≤416+out.putWork+out.eraseWork ∧ out.putCalls≤1 ∧ out.eraseCalls≤1 := by
  have hw:=hr.1.width_bound
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (by omega)
  have hload:=WordHashWordRecordLoad.load_refinement oldStart oldCap state.oldHead state.oldCount (tailInput state) ho (by omega)
  have hloadWork:=WordHashWordRecordLoad.load_work (environment width oldStart oldCap state.oldHead state.oldCount) (tailInput state)
  dsimp only [WordHashWordRecordLoad.expected] at hload
  have hmem : (tailInput state).memory=state.memory :=rfl
  have hcursor : (tailInput state).packet.cursor=state.oldCount :=rfl
  rw [hmem,hcursor] at hload
  dsimp only [execute]
  cases hl : WordHashHeapBank.load state.memory oldStart oldCap state.oldCount state.oldCount with
  | none =>
    rw [hl] at hload
    dsimp only at hload
    have ht : test (environment width oldStart oldCap state.oldHead state.oldCount)
        (run (environment width oldStart oldCap state.oldHead state.oldCount) WordHashWordRecordLoad.loadCode (tailInput state)).1 missing=(true,3) :=by
      simp only [hload,missing,test,evaluate,WordHashScalarLanguage.get,h0,decide_true]
    rw [ht]
    simp only [ite_true,hload,WordHashHeapMigration.transfer,WordHashHeapUnlink.load,oldState,hl]
    refine ⟨?_,by omega,by decide,by decide⟩
    exact True.intro
  | some node =>
    rw [hl] at hload
    dsimp only at hload
    have ht : test (environment width oldStart oldCap state.oldHead state.oldCount)
        (run (environment width oldStart oldCap state.oldHead state.oldCount) WordHashWordRecordLoad.loadCode (tailInput state)).1 missing=(false,3) :=by
      simp only [hload,missing,test,evaluate,WordHashScalarLanguage.get,h0,h1,Nat.one_ne_zero,decide_false]
    rw [ht]
    simp only [Bool.false_eq_true,ite_false,hload]
    have he:=WordHashWordDual.put_refinement oldStart oldCap newStart newCap
      (State.mk state.memory state.oldHead state.oldCount state.newHead state.newCount)
      oldHash newHash old new hr node.key node.value ho hn hs
    have hstate:=congrArg Prod.snd he.1
    dsimp only at hstate
    have hraw:=heap_transfer_step oldStart oldCap newStart newCap state oldHash newHash node hl
    refine ⟨hstate.trans hraw.symm,?_,?_,?_⟩
    · have h:=he.2.1;omega
    · have h:=he.2.2.1;omega
    · exact he.2.2.2

theorem preserves {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    ∃ changedOld changedNew,WordHashLazyMigration.Rep oldHash newHash oldCap newCap changedOld changedNew
        (view oldStart oldCap newStart newCap (execute oldStart oldCap newStart newCap state oldHash newHash).state) ∧
      WordHashMigration.unionView changedOld changedNew=WordHashMigration.unionView old new := by
  have he:=(refinement oldStart oldCap newStart newCap state oldHash newHash old new hr ho hn hs).1
  rw [he,WordHashHeapMigration.transfer_refinement oldStart oldCap newStart newCap state oldHash newHash (by omega) (by omega) hs]
  exact WordHashLazyMigration.transfer_preserves oldCap newCap oldCap newCap oldHash newHash old new _ hr

theorem progress {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (positive : 0<state.oldCount.val) (fits : state.oldCount.val+state.newCount.val≤newCap)
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let out:=execute oldStart oldCap newStart newCap state oldHash newHash
    out.state.oldCount.val+1=state.oldCount.val ∧ out.state.newCount.val=state.newCount.val+1 ∧
    out.state.oldCount.val+out.state.newCount.val=state.oldCount.val+state.newCount.val := by
  have he:=(refinement oldStart oldCap newStart newCap state oldHash newHash old new hr ho hn hs).1
  have hv:=WordHashHeapMigration.transfer_refinement oldStart oldCap newStart newCap state oldHash newHash (by omega) (by omega) hs
  have hc:=WordHashLazyMigration.transfer_progress oldCap newCap oldCap newCap oldHash newHash old new _ hr positive fits
  rw [←hv] at hc
  dsimp only [WordHashHeapMigration.view,WordHashHeapPut.view,WordHashHeapMigration.oldState,WordHashHeapMigration.newState,
    WordHashHeapBank.project] at hc
  dsimp only
  rw [he]
  exact hc

end DynamicLexBFS.WordHashWordTransfer
