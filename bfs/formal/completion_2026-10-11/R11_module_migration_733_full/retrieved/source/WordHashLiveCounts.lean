module
public import WordHashResizeController

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLiveCounts
open WordHashLookupPacket WordHashBoundedMap
open WordHashLazyMigration (Banks Rep)

theorem erase_miss {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashLazyBank.State width)
    (hr : WordHashLazyAPI.Rep hash capacity records state) (key : Word width)
    (hm : view records key.val=none) : WordHashLazyErase.erase state hash key=state := by
  have hanswer : (decode (WordHashLazyBank.lookup state hash key)).answer=none :=
    (WordHashLazyAPI.query capacity hash records state hr key).trans hm
  have htag : (WordHashLazyBank.lookup state hash key).answerTag.val=0 := by
    by_cases hz : (WordHashLazyBank.lookup state hash key).answerTag.val=0
    · exact hz
    · simp only [decode,hz,ite_false] at hanswer;cases hanswer
  simp only [WordHashLazyErase.erase,WordHashLazyErase.hit,htag,ite_true]

theorem erase_delta {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashLazyBank.State width)
    (hr : WordHashLazyAPI.Rep hash capacity records state) (key : Word width) :
    (WordHashLazyErase.erase state hash key).count.val=
      if view records key.val=none then state.count.val else state.count.val-1 := by
  by_cases hm : view records key.val=none
  · rw [erase_miss capacity hash records state hr key hm,ite_eq_left hm]
  · have hc:=WordHashLazyAPI.erase_hit_count capacity hash records state hr key hm
    rw [ite_eq_right hm];omega

theorem put_delta {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state changed : WordHashLazyBank.State width)
    (hr : WordHashLazyAPI.Rep hash capacity records state) (key value : Word width)
    (hp : WordHashLazyAPI.put state hash key value=some changed) :
    changed.count.val=if view records key.val=none then state.count.val+1 else state.count.val := by
  have hout:=WordHashLazyAPI.put_output capacity hash records state changed hr key value hp
  have hold:=(WordHashLazyAPI.layout capacity hash records state hr).1
  have hnew:=(WordHashLazyAPI.layout capacity hash _ changed hout.1).1
  rw [hnew,hold]
  cases hm : view records key.val with
  | none => simp only [putRecords,hm,List.length_cons,ite_true]
  | some previous => simp only [putRecords,hm,List.length_map,Option.some_ne_none,ite_false]

theorem erase_bounds {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashLazyBank.State width)
    (hr : WordHashLazyAPI.Rep hash capacity records state) (key : Word width) :
    (WordHashLazyErase.erase state hash key).count.val≤state.count.val ∧
      state.count.val≤(WordHashLazyErase.erase state hash key).count.val+1 := by
  rw [erase_delta capacity hash records state hr key]
  by_cases hm : view records key.val=none <;> simp only [hm,ite_true,ite_false] <;> omega

theorem dual_erase_bounds {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (WordHashGlobalBuild.Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks) (key : Word width) :
    let changed:=WordHashLazySchedule.erase oldHash newHash banks key
    changed.old.count.val+changed.new.count.val≤banks.old.count.val+banks.new.count.val ∧
      banks.old.count.val+banks.new.count.val≤changed.old.count.val+changed.new.count.val+1 := by
  have ho:=erase_bounds oldCapacity oldHash old banks.old hr.1 key
  have hn:=erase_bounds newCapacity newHash new banks.new hr.2.1 key
  rcases hr.2.2 key.val with hm | hm
  · have hi:=erase_miss oldCapacity oldHash old banks.old hr.1 key hm
    simp only [WordHashLazySchedule.erase,hi];omega
  · have hi:=erase_miss newCapacity newHash new banks.new hr.2.1 key hm
    simp only [WordHashLazySchedule.erase,hi];omega

theorem dual_put_bounds {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (WordHashGlobalBuild.Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks) (key value : Word width)
    (room : new.length<newCapacity) :
    let changed:=(WordHashLazySchedule.put oldHash newHash banks key value).2
    banks.old.count.val+banks.new.count.val≤changed.old.count.val+changed.new.count.val ∧
      changed.old.count.val+changed.new.count.val≤banks.old.count.val+banks.new.count.val+1 := by
  obtain ⟨updated,hput,_,_⟩:=WordHashLazyAPI.put_correct newCapacity newHash new banks.new hr.2.1 key value (Or.inr room)
  have hn:=put_delta newCapacity newHash new banks.new updated hr.2.1 key value hput
  have ho:=erase_delta oldCapacity oldHash old banks.old hr.1 key
  have hob:=erase_bounds oldCapacity oldHash old banks.old hr.1 key
  simp only [WordHashLazySchedule.put,hput]
  rcases hr.2.2 key.val with hm | hm
  · rw [ite_eq_left hm] at ho
    by_cases hnew : view new key.val=none <;> simp only [hnew,ite_true,ite_false] at hn <;> omega
  · rw [ite_eq_left hm] at hn
    by_cases hold : view old key.val=none <;> simp only [hold,ite_true,ite_false] at ho <;> omega

theorem scheduled_put_laws {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (WordHashGlobalBuild.Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks) (key value : Word width)
    (active : 0<banks.old.count.val)
    (slack : 4*(banks.old.count.val+banks.new.count.val)+banks.old.count.val≤4*newCapacity) :
    let next:=(WordHashLazySchedule.scheduledPut oldHash newHash banks key value).2.1
    banks.old.count.val+banks.new.count.val≤next.old.count.val+next.new.count.val ∧
      next.old.count.val+next.new.count.val≤banks.old.count.val+banks.new.count.val+1 ∧
      (0<next.old.count.val → next.old.count.val+4≤banks.old.count.val) := by
  have hl:=WordHashLazyAPI.layout newCapacity newHash new banks.new hr.2.1
  have room : new.length<newCapacity := by rw [←hl.1];omega
  obtain ⟨editedOld,editedNew,hrep,reply,_,hbound,htotal⟩:=WordHashLazySchedule.put_admitted oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key value room
  have hc:=dual_put_bounds oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key value room
  have fits : (WordHashLazySchedule.put oldHash newHash banks key value).2.old.count.val+
      (WordHashLazySchedule.put oldHash newHash banks key value).2.new.count.val≤newCapacity := by omega
  obtain ⟨_,_,_,_,hcount,_,hsum⟩:=WordHashLazyMigration.batch_correct oldCapacity newCapacity oldBuckets newBuckets 4 oldHash newHash editedOld editedNew
    (WordHashLazySchedule.put oldHash newHash banks key value).2 hrep fits
  simp only [WordHashLazySchedule.scheduledPut,reply,ite_true]
  refine ⟨by rw [hsum];exact hc.1,by rw [hsum];exact hc.2,?_⟩
  intro hp
  rw [hcount] at hp ⊢
  omega

theorem scheduled_erase_laws {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (WordHashGlobalBuild.Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks) (key : Word width)
    (slack : 4*(banks.old.count.val+banks.new.count.val)+banks.old.count.val≤4*newCapacity) :
    let next:=(WordHashLazySchedule.scheduledErase oldHash newHash banks key).1
    next.old.count.val+next.new.count.val≤banks.old.count.val+banks.new.count.val ∧
      banks.old.count.val+banks.new.count.val≤next.old.count.val+next.new.count.val+1 ∧
      (0<next.old.count.val → next.old.count.val+4≤banks.old.count.val) := by
  obtain ⟨editedOld,editedNew,hrep,_,hbound,hnewbound⟩:=WordHashLazySchedule.erase_admitted oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key
  have hc:=dual_erase_bounds oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key
  have fits : (WordHashLazySchedule.erase oldHash newHash banks key).old.count.val+
      (WordHashLazySchedule.erase oldHash newHash banks key).new.count.val≤newCapacity := by omega
  obtain ⟨_,_,_,_,hcount,_,hsum⟩:=WordHashLazyMigration.batch_correct oldCapacity newCapacity oldBuckets newBuckets 4 oldHash newHash editedOld editedNew
    (WordHashLazySchedule.erase oldHash newHash banks key) hrep fits
  simp only [WordHashLazySchedule.scheduledErase]
  refine ⟨by rw [hsum];exact hc.1,by rw [hsum];exact hc.2,?_⟩
  intro hp
  rw [hcount] at hp ⊢
  omega

end DynamicLexBFS.WordHashLiveCounts
