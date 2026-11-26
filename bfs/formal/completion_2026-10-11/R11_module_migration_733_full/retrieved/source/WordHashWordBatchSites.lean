module
public import WordHashWordTransferSites

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordBatchSites
open WordHashLookupPacket
open WordHashHeapMigration (State view)

def events {width : Nat} (oldStart oldCap newStart newCap : Nat)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (remaining : Word width) (state : State width) : List (WordHashWordEraseSites.Event width) :=
  if _hz : remaining.val=0 then [] else
    if state.oldCount.val=0 then [] else
      WordHashWordTransferSites.events oldStart oldCap newStart newCap state oldHash newHash ++
      events oldStart oldCap newStart newCap oldHash newHash (word width (remaining.val-1))
        (WordHashWordTransfer.execute oldStart oldCap newStart newCap state oldHash newHash).state
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)]
  omega

theorem charge_append {width : Nat} (left right : List (WordHashWordEraseSites.Event width)) :
    WordHashWordEraseSites.charge (left++right)=WordHashWordEraseSites.charge left+WordHashWordEraseSites.charge right := by
  simp only [WordHashWordEraseSites.charge,List.map_append,List.sum_append]

theorem work_and_length {width : Nat} (oldStart oldCap newStart newCap : Nat)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (remaining : Word width) (state : State width) (hw : 7<2^width) :
    let out:=WordHashWordMigrationBatch.execute oldStart oldCap newStart newCap oldHash newHash remaining state
    out.work≤560*out.transfers+8+WordHashWordEraseSites.charge (events oldStart oldCap newStart newCap oldHash newHash remaining state) ∧
      (events oldStart oldCap newStart newCap oldHash newHash remaining state).length≤5*out.transfers := by
  generalize heq : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    dsimp only
    by_cases hz : remaining.val=0
    · rw [WordHashWordMigrationBatch.execute,dite_eq_left hz,events,dite_eq_left hz]
      simp only [WordHashWordEraseSites.charge,List.map,List.sum_nil,List.length_nil]
      exact ⟨by decide,by decide⟩
    · have hv:=word_value width (remaining.val-1) (by have h:=remaining.isLt;omega)
      rw [WordHashWordMigrationBatch.execute,dite_eq_right hz,events,dite_eq_right hz]
      by_cases he : state.oldCount.val=0
      · simp only [he,ite_true,WordHashWordEraseSites.charge,List.map,List.sum_nil,List.length_nil]
        exact ⟨by decide,by decide⟩
      · simp only [he,ite_false]
        have ht:=ih (remaining.val-1) (by omega) (word width (remaining.val-1))
          (WordHashWordTransfer.execute oldStart oldCap newStart newCap state oldHash newHash).state hv
        dsimp only at ht
        have hs:=WordHashWordTransferSites.work_covered oldStart oldCap newStart newCap state oldHash newHash hw
        have hl:=WordHashWordTransferSites.events_length oldStart oldCap newStart newCap state oldHash newHash
        rw [charge_append,List.length_append]
        exact ⟨by have h:=ht.1;omega,by have h:=ht.2;omega⟩

theorem events_coupled {width : Nat} (oldStart oldCap newStart newCap : Nat) (remaining : Word width)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (WordHashGlobalBuild.Entry width)) (left right : State width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : WordHashPairedSlots.Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    (events oldStart oldCap newStart newCap lo ln remaining left).map WordHashWordEraseSites.Event.site=
      (events oldStart oldCap newStart newCap ro rn remaining right).map WordHashWordEraseSites.Event.site := by
  generalize heq : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining left right ol nl orr nr with
  | ind n ih =>
    subst n
    have hncount : left.oldCount.val=right.oldCount.val:=hc.1.1
    by_cases hz : remaining.val=0
    · rw [events,dite_eq_left hz,events,dite_eq_left hz]
    · have hv:=word_value width (remaining.val-1) (by have h:=remaining.isLt;omega)
      conv =>
        lhs
        rw [events,dite_eq_right hz]
      conv =>
        rhs
        rw [events,dite_eq_right hz]
      by_cases he : left.oldCount.val=0
      · have he' : right.oldCount.val=0:=hncount.symm.trans he
        simp only [he,he',ite_true]
      · have he' : ¬right.oldCount.val=0:=by omega
        simp only [he,he',ite_false,List.map_append]
        have hh:=WordHashWordTransferSites.events_coupled oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right hl hr hc ho hn hs
        have hp:=WordHashWordPairedSlots.transfer_coupled oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right hl hr hc ho hn hs
        obtain ⟨cl,dl,hl',_⟩:=WordHashWordTransfer.preserves oldStart oldCap newStart newCap left lo ln ol nl hl ho hn hs
        obtain ⟨cr,dr,hr',_⟩:=WordHashWordTransfer.preserves oldStart oldCap newStart newCap right ro rn orr nr hr ho hn hs
        have ht:=ih (remaining.val-1) (by omega) (word width (remaining.val-1)) cl dl cr dr
          (WordHashWordTransfer.execute oldStart oldCap newStart newCap left lo ln).state
          (WordHashWordTransfer.execute oldStart oldCap newStart newCap right ro rn).state hl' hr' hp hv
        rw [hh,ht]

end DynamicLexBFS.WordHashWordBatchSites
