module
public import WordHashWordPairedSlots

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashSlotSchedule
open WordHashLookupPacket WordHashGlobalBuild
open WordHashLazyMigration (Banks Rep)
open WordHashPairedSlots (Paired)

theorem scheduled_put_coupled {width oldBuckets newBuckets : Nat} (oldCap newCap : Nat)
    (lo ro : Word width → Fin oldBuckets) (ln rn : Word width → Fin newBuckets)
    (ol nl orr nr : List (Entry width)) (left right : Banks width) (key value : Word width)
    (hl : Rep lo ln oldCap newCap ol nl left) (hr : Rep ro rn oldCap newCap orr nr right)
    (hc : Paired oldBuckets newBuckets left right) (room : nl.length<newCap) :
    let l:=WordHashLazySchedule.scheduledPut lo ln left key value
    let r:=WordHashLazySchedule.scheduledPut ro rn right key value
    l.1=r.1 ∧ Paired oldBuckets newBuckets l.2.1 r.2.1 ∧ l.2.2=r.2.2 := by
  have ll:=(WordHashLazyAPI.layout newCap ln nl left.new hl.2.1).1
  have rl:=(WordHashLazyAPI.layout newCap rn nr right.new hr.2.1).1
  have hcount : left.new.count.val=right.new.count.val:=hc.2.1
  have rr : nr.length<newCap :=by omega
  obtain ⟨ol',nl',hl',la,_,_,_⟩:=WordHashLazySchedule.put_admitted oldCap newCap oldBuckets newBuckets lo ln ol nl left hl key value room
  obtain ⟨orr',nr',hr',ra,_,_,_⟩:=WordHashLazySchedule.put_admitted oldCap newCap oldBuckets newBuckets ro rn orr nr right hr key value rr
  have he:=WordHashPairedSlots.put_coupled oldCap newCap lo ro ln rn ol nl orr nr left right key value hl hr hc
  have hb:=WordHashPairedSlots.run_coupled oldCap newCap 4 lo ro ln rn ol' nl' orr' nr'
    (WordHashLazySchedule.put lo ln left key value).2 (WordHashLazySchedule.put ro rn right key value).2 hl' hr' he.2
  dsimp only
  simp only [WordHashLazySchedule.scheduledPut,la,ra,ite_true]
  refine ⟨?_,hb.1,hb.2⟩
  first | rfl | exact True.intro

theorem scheduled_erase_coupled {width oldBuckets newBuckets : Nat} (oldCap newCap : Nat)
    (lo ro : Word width → Fin oldBuckets) (ln rn : Word width → Fin newBuckets)
    (ol nl orr nr : List (Entry width)) (left right : Banks width) (key : Word width)
    (hl : Rep lo ln oldCap newCap ol nl left) (hr : Rep ro rn oldCap newCap orr nr right)
    (hc : Paired oldBuckets newBuckets left right) :
    let l:=WordHashLazySchedule.scheduledErase lo ln left key
    let r:=WordHashLazySchedule.scheduledErase ro rn right key
    Paired oldBuckets newBuckets l.1 r.1 ∧ l.2=r.2 := by
  obtain ⟨ol',nl',hl',_,_,_⟩:=WordHashLazySchedule.erase_admitted oldCap newCap oldBuckets newBuckets lo ln ol nl left hl key
  obtain ⟨orr',nr',hr',_,_,_⟩:=WordHashLazySchedule.erase_admitted oldCap newCap oldBuckets newBuckets ro rn orr nr right hr key
  have he:=WordHashPairedSlots.erase_coupled oldCap newCap lo ro ln rn ol nl orr nr left right key hl hr hc
  exact WordHashPairedSlots.run_coupled oldCap newCap 4 lo ro ln rn ol' nl' orr' nr'
    (WordHashLazySchedule.erase lo ln left key) (WordHashLazySchedule.erase ro rn right key) hl' hr' he

end DynamicLexBFS.WordHashSlotSchedule
