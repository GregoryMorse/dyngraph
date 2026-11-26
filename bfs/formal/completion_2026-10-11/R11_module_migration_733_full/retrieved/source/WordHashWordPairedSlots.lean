module
public import WordHashPairedSlots

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordPairedSlots
open WordHashLookupPacket
open WordHashGlobalBuild (Entry)
open WordHashHeapMigration (State view)
open WordHashPairedSlots (Paired)

theorem put_coupled {width : Nat} (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (Entry width)) (left right : State width) (key value : Word width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let l:=WordHashWordDual.put oldStart oldCap newStart newCap left lo ln key value
    let r:=WordHashWordDual.put oldStart oldCap newStart newCap right ro rn key value
    l.accepted=r.accepted ∧ Paired oldCap newCap (view oldStart oldCap newStart newCap l.state) (view oldStart oldCap newStart newCap r.state) := by
  have wl:=(WordHashWordDual.put_refinement oldStart oldCap newStart newCap left lo ln ol nl hl key value ho hn hs).1
  have wr:=(WordHashWordDual.put_refinement oldStart oldCap newStart newCap right ro rn orr nr hr key value ho hn hs).1
  have pl:=WordHashHeapSchedule.put_refinement oldStart oldCap newStart newCap left lo ln key value (by omega) (by omega) hs
  have pr:=WordHashHeapSchedule.put_refinement oldStart oldCap newStart newCap right ro rn key value (by omega) (by omega) hs
  have lv : ((WordHashWordDual.put oldStart oldCap newStart newCap left lo ln key value).accepted,
      view oldStart oldCap newStart newCap (WordHashWordDual.put oldStart oldCap newStart newCap left lo ln key value).state)=
        WordHashLazySchedule.put lo ln (view oldStart oldCap newStart newCap left) key value :=by rw [←pl,←wl]
  have rv : ((WordHashWordDual.put oldStart oldCap newStart newCap right ro rn key value).accepted,
      view oldStart oldCap newStart newCap (WordHashWordDual.put oldStart oldCap newStart newCap right ro rn key value).state)=
        WordHashLazySchedule.put ro rn (view oldStart oldCap newStart newCap right) key value :=by rw [←pr,←wr]
  have lr:=congrArg Prod.fst lv
  have rr:=congrArg Prod.fst rv
  have ls:=congrArg Prod.snd lv
  have rs:=congrArg Prod.snd rv
  dsimp only at lr rr ls rs
  dsimp only
  rw [lr,rr,ls,rs]
  exact WordHashPairedSlots.put_coupled oldCap newCap lo ro ln rn ol nl orr nr _ _ key value hl hr hc

theorem erase_coupled {width : Nat} (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (Entry width)) (left right : State width) (key : Word width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    Paired oldCap newCap
      (view oldStart oldCap newStart newCap (WordHashWordEraseSchedule.erase oldStart oldCap newStart newCap left lo ln key).state)
      (view oldStart oldCap newStart newCap (WordHashWordEraseSchedule.erase oldStart oldCap newStart newCap right ro rn key).state) := by
  rw [(WordHashWordEraseSchedule.refinement oldStart oldCap newStart newCap left lo ln ol nl key hl ho hn hs).1,
    (WordHashWordEraseSchedule.refinement oldStart oldCap newStart newCap right ro rn orr nr key hr ho hn hs).1,
    WordHashHeapSchedule.erase_refinement oldStart oldCap newStart newCap left lo ln key (by omega) (by omega) hs,
    WordHashHeapSchedule.erase_refinement oldStart oldCap newStart newCap right ro rn key (by omega) (by omega) hs]
  exact WordHashPairedSlots.erase_coupled oldCap newCap lo ro ln rn ol nl orr nr _ _ key hl hr hc

theorem transfer_coupled {width : Nat} (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (Entry width)) (left right : State width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    Paired oldCap newCap
      (view oldStart oldCap newStart newCap (WordHashWordTransfer.execute oldStart oldCap newStart newCap left lo ln).state)
      (view oldStart oldCap newStart newCap (WordHashWordTransfer.execute oldStart oldCap newStart newCap right ro rn).state) := by
  rw [(WordHashWordTransfer.refinement oldStart oldCap newStart newCap left lo ln ol nl hl ho hn hs).1,
    (WordHashWordTransfer.refinement oldStart oldCap newStart newCap right ro rn orr nr hr ho hn hs).1,
    WordHashHeapMigration.transfer_refinement oldStart oldCap newStart newCap left lo ln (by omega) (by omega) hs,
    WordHashHeapMigration.transfer_refinement oldStart oldCap newStart newCap right ro rn (by omega) (by omega) hs]
  exact WordHashPairedSlots.transfer_coupled oldCap newCap lo ro ln rn ol nl orr nr _ _ hl hr hc

theorem batch_coupled {width : Nat} (oldStart oldCap newStart newCap : Nat) (remaining : Word width)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (Entry width)) (left right : State width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    let l:=WordHashWordMigrationBatch.execute oldStart oldCap newStart newCap lo ln remaining left
    let r:=WordHashWordMigrationBatch.execute oldStart oldCap newStart newCap ro rn remaining right
    Paired oldCap newCap (view oldStart oldCap newStart newCap l.state) (view oldStart oldCap newStart newCap r.state) ∧ l.transfers=r.transfers := by
  have le:=(WordHashWordMigrationBatch.refinement oldStart oldCap newStart newCap lo ln remaining left ol nl hl ho hn hs).1
  have re:=(WordHashWordMigrationBatch.refinement oldStart oldCap newStart newCap ro rn remaining right orr nr hr ho hn hs).1
  have ls:=congrArg Prod.fst le
  have rs:=congrArg Prod.fst re
  have lc:=congrArg Prod.snd le
  have rc:=congrArg Prod.snd re
  dsimp only at ls rs lc rc
  have lv : (view oldStart oldCap newStart newCap (WordHashWordMigrationBatch.execute oldStart oldCap newStart newCap lo ln remaining left).state,
      (WordHashWordMigrationBatch.execute oldStart oldCap newStart newCap lo ln remaining left).transfers)=
        WordHashLazyMigration.run lo ln remaining.val (view oldStart oldCap newStart newCap left) :=by
    rw [ls,lc]
    exact WordHashHeapMigration.run_refinement oldStart oldCap newStart newCap remaining.val left lo ln (by omega) (by omega) hs
  have rv : (view oldStart oldCap newStart newCap (WordHashWordMigrationBatch.execute oldStart oldCap newStart newCap ro rn remaining right).state,
      (WordHashWordMigrationBatch.execute oldStart oldCap newStart newCap ro rn remaining right).transfers)=
        WordHashLazyMigration.run ro rn remaining.val (view oldStart oldCap newStart newCap right) :=by
    rw [rs,rc]
    exact WordHashHeapMigration.run_refinement oldStart oldCap newStart newCap remaining.val right ro rn (by omega) (by omega) hs
  have lstate:=congrArg Prod.fst lv
  have rstate:=congrArg Prod.fst rv
  have lcalls:=congrArg Prod.snd lv
  have rcalls:=congrArg Prod.snd rv
  dsimp only at lstate rstate lcalls rcalls
  dsimp only
  rw [lstate,rstate,lcalls,rcalls]
  exact WordHashPairedSlots.run_coupled oldCap newCap remaining.val lo ro ln rn ol nl orr nr _ _ hl hr hc

end DynamicLexBFS.WordHashWordPairedSlots
