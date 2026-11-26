module
public import WordHashWordEraseSites

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordDualSites
open WordHashLookupPacket WordHashWordFields WordHashWordEraseSites
open WordHashHeapMigration (State oldState newState installNew view)

def events {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key value : Word width) : List (WordHashWordEraseSites.Event width) :=
  let placed:=WordHashWordPut.execute (environment width newStart newCap state.newHead state.newCount) value
    (WordHashWordErase.entry (newState state) (word width (newHash key).val) state.newCount key (word width 0))
  let first : WordHashWordEraseSites.Event width:=⟨⟨.put,key⟩,placed.work⟩
  match WordHashWordPut.value placed with
  | none => [first]
  | some bank =>
    let both:=installNew state bank
    first :: WordHashWordEraseSites.events oldStart oldCap both.oldHead both.oldCount oldHash
      (WordHashWordErase.entry (oldState both) (word width (oldHash key).val) both.oldCount key (word width 0))

theorem events_length {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key value : Word width) :
    (events oldStart oldCap newStart newCap state oldHash newHash key value).length≤5 := by
  cases ha : WordHashWordPut.value
      (WordHashWordPut.execute (environment width newStart newCap state.newHead state.newCount) value
        (WordHashWordErase.entry (newState state) (word width (newHash key).val) state.newCount key (word width 0))) with
  | none => simp only [events,ha,List.length_cons,List.length_nil];omega
  | some bank =>
    simp only [events,ha,List.length_cons]
    have h:=WordHashWordEraseSites.events_length oldStart oldCap (installNew state bank).oldHead (installNew state bank).oldCount oldHash
      (WordHashWordErase.entry (oldState (installNew state bank)) (word width (oldHash key).val) (installNew state bank).oldCount key (word width 0))
    omega

theorem work_covered {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (key value : Word width)
    (hw : 7<2^width) :
    (WordHashWordDual.put oldStart oldCap newStart newCap state oldHash newHash key value).work≤
      384+charge (events oldStart oldCap newStart newCap state oldHash newHash key value) := by
  cases ha : WordHashWordPut.value
      (WordHashWordPut.execute (environment width newStart newCap state.newHead state.newCount) value
        (WordHashWordErase.entry (newState state) (word width (newHash key).val) state.newCount key (word width 0))) with
  | none => simp only [WordHashWordDual.put,events,ha,charge,List.map,List.sum_cons,List.sum_nil];omega
  | some bank =>
    have h:=WordHashWordEraseSites.work_covered oldStart oldCap (installNew state bank).oldHead (installNew state bank).oldCount oldHash
      (WordHashWordErase.entry (oldState (installNew state bank)) (word width (oldHash key).val) (installNew state bank).oldCount key (word width 0)) hw
    simp only [WordHashWordDual.put,events,ha,charge,List.map,List.sum_cons]
    unfold charge at h
    omega

theorem observed_sites {width : Nat} (oldStart oldCap newStart newCap : Nat) (state : State width)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (old new : List (WordHashGlobalBuild.Entry width)) (key value : Word width)
    (hr : WordHashLazyMigration.Rep oldHash newHash oldCap newCap old new (view oldStart oldCap newStart newCap state))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    (events oldStart oldCap newStart newCap state oldHash newHash key value).map WordHashWordEraseSites.Event.site=
      ⟨.put,key⟩ :: (if (WordHashWordDual.put oldStart oldCap newStart newCap state oldHash newHash key value).accepted then
        WordHashWordEraseSites.planned oldStart oldCap (oldState state) oldHash key else []) := by
  let input:=WordHashWordErase.entry (newState state) (word width (newHash key).val) state.newCount key (word width 0)
  have hp:=WordHashWordPut.refinement newStart newCap state.newHead state.newCount value input newHash new hr.2.1 rfl hn
  dsimp only at hp
  cases ha : WordHashWordPut.value
      (WordHashWordPut.execute (environment width newStart newCap state.newHead state.newCount) value input) with
  | none => simp only [input] at ha;simp only [events,WordHashWordDual.put,ha,List.map,ite_false,Bool.false_eq_true]
  | some bank =>
    have hput : WordHashHeapPut.put newStart newCap (newState state) newHash key value=some bank:=hp.1.symm.trans ha
    have hold:=WordHashWordDual.source_rep_after_put oldStart oldCap newStart newCap state oldHash newHash old key value bank hr.1 hput ho hn hs
    have hf:=WordHashHeapFrame.put_frame newStart newCap (newState state) bank newHash key value (by omega) hput
    have hv:=congrArg WordHashLazyMigration.Banks.old
      (WordHashHeapMigration.install_new_view oldStart oldCap newStart newCap state bank hf (by omega) hs)
    dsimp only at hv
    have he:=WordHashWordEraseSites.observed_sites oldStart oldCap state.oldHead state.oldCount oldHash old
      (WordHashWordErase.entry (oldState (installNew state bank)) (word width (oldHash key).val) state.oldCount key (word width 0)) hold rfl ho
    have hplan:=WordHashWordEraseSites.planned_view oldStart oldCap (oldState (installNew state bank)) (oldState state) oldHash key hv
    simp only [input] at ha
    simp only [events,WordHashWordDual.put,ha,List.map,ite_true]
    exact congrArg (fun tail=>({kind:=Kind.put,key:=key} : Site width)::tail) (he.trans hplan)

theorem events_coupled {width : Nat} (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (WordHashGlobalBuild.Entry width)) (left right : State width) (key value : Word width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : WordHashPairedSlots.Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    (events oldStart oldCap newStart newCap left lo ln key value).map WordHashWordEraseSites.Event.site=
      (events oldStart oldCap newStart newCap right ro rn key value).map WordHashWordEraseSites.Event.site := by
  rw [observed_sites oldStart oldCap newStart newCap left lo ln ol nl key value hl ho hn hs,
    observed_sites oldStart oldCap newStart newCap right ro rn orr nr key value hr ho hn hs]
  have ha:=(WordHashWordPairedSlots.put_coupled oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right key value hl hr hc ho hn hs).1
  have hp:=WordHashWordEraseSites.planned_coupled oldStart oldStart oldCap (oldState left) (oldState right) lo ro ol orr key hl.1 hr.1 hc.1
  rw [ha,hp]

end DynamicLexBFS.WordHashWordDualSites
