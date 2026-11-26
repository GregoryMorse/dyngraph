module
public import WordHashWordDualSites

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordTransferSites
open WordHashLookupPacket WordHashWordProgram WordHashWordFields
open WordHashHeapMigration (State oldState view)

def events {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) :
    List (WordHashWordEraseSites.Event width) :=
  let loaded:=run (environment width oldStart oldCap state.oldHead state.oldCount)
    WordHashWordRecordLoad.loadCode (WordHashWordTransfer.tailInput state)
  if (test (environment width oldStart oldCap state.oldHead state.oldCount) loaded.1 WordHashWordTransfer.missing).1 then [] else
    WordHashWordDualSites.events oldStart oldCap newStart newCap {state with memory:=loaded.1.memory}
      oldHash newHash loaded.1.packet.key loaded.1.packet.value

theorem events_length {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) :
    (events oldStart oldCap newStart newCap state oldHash newHash).length≤5 := by
  unfold events
  dsimp only
  split
  · change 0≤5;decide
  · exact WordHashWordDualSites.events_length _ _ _ _ _ _ _ _ _

theorem work_covered {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (hw : 7<2^width) :
    (WordHashWordTransfer.execute oldStart oldCap newStart newCap state oldHash newHash).work≤
      544+WordHashWordEraseSites.charge (events oldStart oldCap newStart newCap state oldHash newHash) := by
  let loaded:=run (environment width oldStart oldCap state.oldHead state.oldCount)
    WordHashWordRecordLoad.loadCode (WordHashWordTransfer.tailInput state)
  have hl : loaded.2≤96:=WordHashWordRecordLoad.load_work _ _
  have ht : (test (environment width oldStart oldCap state.oldHead state.oldCount) loaded.1 WordHashWordTransfer.missing).2=3:=rfl
  have hp:=WordHashWordDualSites.work_covered oldStart oldCap newStart newCap {state with memory:=loaded.1.memory}
    oldHash newHash loaded.1.packet.key loaded.1.packet.value hw
  unfold WordHashWordTransfer.execute events
  dsimp only [loaded] at hl ht hp ⊢
  by_cases hm : (test (environment width oldStart oldCap state.oldHead state.oldCount)
      (run (environment width oldStart oldCap state.oldHead state.oldCount)
        WordHashWordRecordLoad.loadCode (WordHashWordTransfer.tailInput state)).1 WordHashWordTransfer.missing).1=true
  · simp only [hm,ite_true,WordHashWordEraseSites.charge,List.map,List.sum_nil]
    rw [ht];omega
  · simp only [hm,Bool.false_eq_true,ite_false]
    rw [ht];omega

theorem observed_events {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (ho : oldStart+7*oldCap<2^width) (hw : 7<2^width) :
    events oldStart oldCap newStart newCap state oldHash newHash=
      match WordHashHeapBank.load state.memory oldStart oldCap state.oldCount state.oldCount with
      | none => []
      | some node => WordHashWordDualSites.events oldStart oldCap newStart newCap state oldHash newHash node.key node.value := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (by omega)
  have hload:=WordHashWordRecordLoad.load_refinement oldStart oldCap state.oldHead state.oldCount (WordHashWordTransfer.tailInput state) ho hw
  dsimp only [WordHashWordRecordLoad.expected] at hload
  have hm : (WordHashWordTransfer.tailInput state).memory=state.memory:=rfl
  have hc : (WordHashWordTransfer.tailInput state).packet.cursor=state.oldCount:=rfl
  rw [hm,hc] at hload
  unfold events
  cases hl : WordHashHeapBank.load state.memory oldStart oldCap state.oldCount state.oldCount with
  | none =>
    rw [hl] at hload
    dsimp only at hload
    simp only [hload,WordHashWordTransfer.missing,test,evaluate,WordHashScalarLanguage.get,h0,decide_true,ite_true]
  | some node =>
    rw [hl] at hload
    dsimp only at hload
    simp only [hload,WordHashWordTransfer.missing,test,evaluate,WordHashScalarLanguage.get,h0,h1,Nat.one_ne_zero,decide_false,Bool.false_eq_true,ite_false]

theorem events_coupled {width : Nat} (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (WordHashGlobalBuild.Entry width)) (left right : State width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : WordHashPairedSlots.Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    (events oldStart oldCap newStart newCap left lo ln).map WordHashWordEraseSites.Event.site=
      (events oldStart oldCap newStart newCap right ro rn).map WordHashWordEraseSites.Event.site := by
  have hw:=hl.1.width_bound
  rw [observed_events oldStart oldCap newStart newCap left lo ln ho (by omega),
    observed_events oldStart oldCap newStart newCap right ro rn ho (by omega)]
  have ht:=WordHashWordSlotTrace.heap_tail_equal oldStart oldStart oldCap (oldState left) (oldState right) lo ro ol orr hl.1 hr.1 hc.1
  cases ll : WordHashHeapBank.load left.memory oldStart oldCap left.oldCount left.oldCount with
  | none =>
    cases rr : WordHashHeapBank.load right.memory oldStart oldCap right.oldCount right.oldCount with
    | none => rfl
    | some node => simp only [oldState,ll,rr,Option.map_none,Option.map_some] at ht;cases ht
  | some node =>
    cases rr : WordHashHeapBank.load right.memory oldStart oldCap right.oldCount right.oldCount with
    | none => simp only [oldState,ll,rr,Option.map_none,Option.map_some] at ht;cases ht
    | some other =>
      simp only [oldState,ll,rr,Option.map_some] at ht
      have hp:=Option.some.inj ht
      have hk:=congrArg Prod.fst hp
      have hv:=congrArg Prod.snd hp
      change node.key=other.key at hk
      change node.value=other.value at hv
      simp only [hk,hv]
      exact WordHashWordDualSites.events_coupled oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right other.key other.value hl hr hc ho hn hs

end DynamicLexBFS.WordHashWordTransferSites
