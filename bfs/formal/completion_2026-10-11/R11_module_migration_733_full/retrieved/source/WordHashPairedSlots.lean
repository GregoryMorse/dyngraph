module
public import WordHashWordSlotHistory

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashPairedSlots
open WordHashLookupPacket WordHashGlobalBuild
open WordHashLazyMigration (Banks Rep)

def Paired {width : Nat} (oldBuckets newBuckets : Nat) (left right : Banks width) : Prop :=
  WordHashSlotPayload.Coupled (WordHashLazyBank.project oldBuckets left.old) (WordHashLazyBank.project oldBuckets right.old) ∧
  WordHashSlotPayload.Coupled (WordHashLazyBank.project newBuckets left.new) (WordHashLazyBank.project newBuckets right.new)

theorem put_coupled {width oldBuckets newBuckets : Nat} (oldCap newCap : Nat)
    (lo ro : Word width → Fin oldBuckets) (ln rn : Word width → Fin newBuckets)
    (ol nl orr nr : List (Entry width)) (left right : Banks width) (key value : Word width)
    (hl : Rep lo ln oldCap newCap ol nl left) (hr : Rep ro rn oldCap newCap orr nr right)
    (hc : Paired oldBuckets newBuckets left right) :
    (WordHashLazySchedule.put lo ln left key value).1=(WordHashLazySchedule.put ro rn right key value).1 ∧
      Paired oldBuckets newBuckets (WordHashLazySchedule.put lo ln left key value).2 (WordHashLazySchedule.put ro rn right key value).2 := by
  have hp:=WordHashWordSlotPut.lazy_put_coupled newCap ln rn nl nr left.new right.new key value hl.2.1 hr.2.1 hc.2
  have he:=WordHashWordSlotTrace.lazy_erase_coupled oldCap lo ro ol orr left.old right.old key hl.1 hr.1 hc.1
  cases lp : WordHashLazyAPI.put left.new ln key value with
  | none =>
    cases rp : WordHashLazyAPI.put right.new rn key value with
    | none =>
      simp only [WordHashLazySchedule.put,lp,rp]
      exact ⟨True.intro,hc⟩
    | some updated =>
      simp only [lp,rp,Option.isSome_none,Option.isSome_some] at hp
      cases hp.1
  | some updated =>
    cases rp : WordHashLazyAPI.put right.new rn key value with
    | none =>
      simp only [lp,rp,Option.isSome_none,Option.isSome_some] at hp
      cases hp.1
    | some changed =>
      simp only [lp,rp,Option.getD_some] at hp
      simp only [WordHashLazySchedule.put,lp,rp]
      exact ⟨True.intro,he,hp.2⟩

theorem erase_coupled {width oldBuckets newBuckets : Nat} (oldCap newCap : Nat)
    (lo ro : Word width → Fin oldBuckets) (ln rn : Word width → Fin newBuckets)
    (ol nl orr nr : List (Entry width)) (left right : Banks width) (key : Word width)
    (hl : Rep lo ln oldCap newCap ol nl left) (hr : Rep ro rn oldCap newCap orr nr right)
    (hc : Paired oldBuckets newBuckets left right) :
    Paired oldBuckets newBuckets (WordHashLazySchedule.erase lo ln left key) (WordHashLazySchedule.erase ro rn right key) :=
  ⟨WordHashWordSlotTrace.lazy_erase_coupled oldCap lo ro ol orr left.old right.old key hl.1 hr.1 hc.1,
   WordHashWordSlotTrace.lazy_erase_coupled newCap ln rn nl nr left.new right.new key hl.2.1 hr.2.1 hc.2⟩

theorem transfer_coupled {width oldBuckets newBuckets : Nat} (oldCap newCap : Nat)
    (lo ro : Word width → Fin oldBuckets) (ln rn : Word width → Fin newBuckets)
    (ol nl orr nr : List (Entry width)) (left right : Banks width)
    (hl : Rep lo ln oldCap newCap ol nl left) (hr : Rep ro rn oldCap newCap orr nr right)
    (hc : Paired oldBuckets newBuckets left right) :
    Paired oldBuckets newBuckets (WordHashLazyMigration.transfer lo ln left) (WordHashLazyMigration.transfer ro rn right) := by
  have ht:=WordHashWordSlotTrace.lazy_tail_equal oldCap lo ro ol orr left.old right.old hl.1 hr.1 hc.1
  cases lp : WordHashLazyBank.load left.old left.old.count with
  | none =>
    cases rp : WordHashLazyBank.load right.old right.old.count with
    | none => simpa only [WordHashLazyMigration.transfer,lp,rp] using hc
    | some record => simp only [lp,rp,Option.map_none,Option.map_some] at ht;cases ht
  | some record =>
    cases rp : WordHashLazyBank.load right.old right.old.count with
    | none => simp only [lp,rp,Option.map_none,Option.map_some] at ht;cases ht
    | some other =>
      simp only [lp,rp,Option.map_some] at ht
      have hp:=Option.some.inj ht
      have hk : record.key=other.key:=congrArg Prod.fst hp
      have hv : record.value=other.value:=congrArg Prod.snd hp
      have le : WordHashLazyMigration.transfer lo ln left=(WordHashLazySchedule.put lo ln left record.key record.value).2 :=by
        simp only [WordHashLazyMigration.transfer,lp,WordHashLazySchedule.put]
        cases WordHashLazyAPI.put left.new ln record.key record.value <;> rfl
      have re : WordHashLazyMigration.transfer ro rn right=(WordHashLazySchedule.put ro rn right other.key other.value).2 :=by
        simp only [WordHashLazyMigration.transfer,rp,WordHashLazySchedule.put]
        cases WordHashLazyAPI.put right.new rn other.key other.value <;> rfl
      rw [le,re,hk,hv]
      exact (put_coupled oldCap newCap lo ro ln rn ol nl orr nr left right other.key other.value hl hr hc).2

theorem run_coupled {width oldBuckets newBuckets : Nat} (oldCap newCap fuel : Nat)
    (lo ro : Word width → Fin oldBuckets) (ln rn : Word width → Fin newBuckets)
    (ol nl orr nr : List (Entry width)) (left right : Banks width)
    (hl : Rep lo ln oldCap newCap ol nl left) (hr : Rep ro rn oldCap newCap orr nr right)
    (hc : Paired oldBuckets newBuckets left right) :
    Paired oldBuckets newBuckets (WordHashLazyMigration.run lo ln fuel left).1 (WordHashLazyMigration.run ro rn fuel right).1 ∧
      (WordHashLazyMigration.run lo ln fuel left).2=(WordHashLazyMigration.run ro rn fuel right).2 := by
  induction fuel generalizing left right ol nl orr nr with
  | zero => exact ⟨hc,rfl⟩
  | succ fuel ih =>
    have hcount : left.old.count.val=right.old.count.val:=hc.1.1
    by_cases hz : left.old.count.val=0
    · have hrz : right.old.count.val=0 :=by omega
      simp only [WordHashLazyMigration.run,hz,hrz,ite_true]
      exact ⟨hc,True.intro⟩
    · have hrz : right.old.count.val≠0 :=by omega
      have hs:=transfer_coupled oldCap newCap lo ro ln rn ol nl orr nr left right hl hr hc
      obtain ⟨ol',nl',hl',_⟩:=WordHashLazyMigration.transfer_preserves oldCap newCap oldBuckets newBuckets lo ln ol nl left hl
      obtain ⟨orr',nr',hr',_⟩:=WordHashLazyMigration.transfer_preserves oldCap newCap oldBuckets newBuckets ro rn orr nr right hr
      have hi:=ih ol' nl' orr' nr' _ _ hl' hr' hs
      simp only [WordHashLazyMigration.run,hz,hrz,ite_false]
      exact ⟨hi.1,congrArg (fun n=>n+1) hi.2⟩

end DynamicLexBFS.WordHashPairedSlots
