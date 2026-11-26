module
public import WordHashLazySchedule

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashResizeMode
open WordHashLookupPacket WordHashBoundedMap
open WordHashMigration (unionView)

inductive Mode (width : Nat) where
  | single (buckets : Nat) (hash : Word width → Fin buckets) (state : WordHashLazyBank.State width)
  | active (oldBuckets newBuckets : Nat) (oldHash : Word width → Fin oldBuckets)
      (newHash : Word width → Fin newBuckets) (banks : WordHashLazyMigration.Banks width)

def Valid {width : Nat} (mode : Mode width) (contents : Nat → Option Nat) : Prop :=
  match mode with
  | .single _ hash state => ∃ capacity records,WordHashLazyAPI.Rep hash capacity records state ∧ view records=contents
  | .active _ _ oldHash newHash banks => ∃ oldCapacity newCapacity old new,
      WordHashLazyMigration.Rep oldHash newHash oldCapacity newCapacity old new banks ∧
      unionView old new=contents ∧
      4*(banks.old.count.val+banks.new.count.val)+banks.old.count.val≤4*newCapacity

def normalize {width : Nat} : Mode width → Mode width
  | .single buckets hash state => .single buckets hash state
  | .active oldBuckets newBuckets oldHash newHash banks =>
    if banks.old.count.val=0 then .single newBuckets newHash banks.new
    else .active oldBuckets newBuckets oldHash newHash banks

def Normal {width : Nat} : Mode width → Prop
  | .single _ _ _ => True
  | .active _ _ _ _ banks => 0<banks.old.count.val

theorem normalize_valid {width : Nat} (mode : Mode width) (contents : Nat → Option Nat)
    (hv : Valid mode contents) : Valid (normalize mode) contents := by
  cases mode with
  | single buckets hash state => exact hv
  | active oldBuckets newBuckets oldHash newHash banks =>
    obtain ⟨oldCapacity,newCapacity,old,new,hr,hmap,slack⟩:=hv
    by_cases hz : banks.old.count.val=0
    · simp only [normalize,hz,ite_true,Valid]
      have ht:=WordHashLazyMigration.retire_correct oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr hz
      exact ⟨newCapacity,new,ht.2.1,ht.2.2.trans hmap⟩
    · simp only [normalize,hz,ite_false]
      exact ⟨oldCapacity,newCapacity,old,new,hr,hmap,slack⟩

theorem normalize_normal {width : Nat} (mode : Mode width) : Normal (normalize mode) := by
  cases mode with
  | single buckets hash state => exact True.intro
  | active oldBuckets newBuckets oldHash newHash banks =>
    by_cases hz : banks.old.count.val=0
    · simp only [normalize,hz,ite_true,Normal]
    · simp only [normalize,hz,ite_false,Normal];omega

def lookup {width : Nat} (mode : Mode width) (key : Word width) : Option Nat :=
  match mode with
  | .single _ hash state => WordHashLazyAPI.answer state hash key
  | .active _ _ oldHash newHash banks =>
    match WordHashLazyAPI.answer banks.new newHash key with
    | some value => some value
    | none => WordHashLazyAPI.answer banks.old oldHash key

theorem lookup_correct {width : Nat} (mode : Mode width) (contents : Nat → Option Nat)
    (hv : Valid mode contents) (key : Word width) : lookup mode key=contents key.val := by
  cases mode with
  | single buckets hash state =>
    obtain ⟨capacity,records,hr,hmap⟩:=hv
    exact (WordHashLazyAPI.query capacity hash records state hr key).trans (congrFun hmap key.val)
  | active oldBuckets newBuckets oldHash newHash banks =>
    obtain ⟨oldCapacity,newCapacity,old,new,hr,hmap,_⟩:=hv
    simp only [lookup,WordHashLazyAPI.query newCapacity newHash new banks.new hr.2.1 key,
      WordHashLazyAPI.query oldCapacity oldHash old banks.old hr.1 key]
    exact congrFun hmap key.val

inductive Edit (width : Nat) where
  | put (key value : Word width)
  | erase (key : Word width)

def effect {width : Nat} (contents : Nat → Option Nat) : Edit width → Nat → Option Nat
  | .put key value => CertificateCellMap.put contents key.val (some value.val)
  | .erase key => CertificateCellMap.put contents key.val none

def applyCore {width : Nat} (mode : Mode width) (edit : Edit width) : Bool × Mode width × Nat :=
  match normalize mode,edit with
  | .single buckets hash state,.put key value =>
    match WordHashLazyAPI.put state hash key value with
    | none => (false,.single buckets hash state,0)
    | some changed => (true,.single buckets hash changed,0)
  | .single buckets hash state,.erase key =>
    (true,.single buckets hash (WordHashLazyErase.erase state hash key),0)
  | .active oldBuckets newBuckets oldHash newHash banks,.put key value =>
    let changed:=WordHashLazySchedule.scheduledPut oldHash newHash banks key value
    (changed.1,normalize (.active oldBuckets newBuckets oldHash newHash changed.2.1),changed.2.2)
  | .active oldBuckets newBuckets oldHash newHash banks,.erase key =>
    let changed:=WordHashLazySchedule.scheduledErase oldHash newHash banks key
    (true,normalize (.active oldBuckets newBuckets oldHash newHash changed.1),changed.2)

theorem core_correct {width : Nat} (mode : Mode width) (contents : Nat → Option Nat)
    (hv : Valid mode contents) (edit : Edit width) :
    Valid (applyCore mode edit).2.1 (if (applyCore mode edit).1 then effect contents edit else contents) ∧
      (applyCore mode edit).2.2≤4 := by
  have hvalid:=normalize_valid mode contents hv
  have hnormal:=normalize_normal mode
  cases he : normalize mode with
  | single buckets hash state =>
    rw [he] at hvalid
    obtain ⟨capacity,records,hr,hmap⟩:=hvalid
    cases edit with
    | put key value =>
      cases hp : WordHashLazyAPI.put state hash key value with
      | none =>
        simp only [applyCore,he,hp,Valid]
        exact ⟨⟨capacity,records,hr,hmap⟩,by omega⟩
      | some changed =>
        have hout:=WordHashLazyAPI.put_output capacity hash records state changed hr key value hp
        simp only [applyCore,he,hp,Valid,ite_true,effect]
        exact ⟨⟨capacity,putRecords records key value,hout.1,by rw [hout.2,hmap]⟩,by omega⟩
    | erase key =>
      obtain ⟨changed,hrep,hout⟩:=WordHashLazyAPI.erase_correct capacity hash records state hr key
      simp only [applyCore,he,Valid,ite_true,effect]
      exact ⟨⟨capacity,changed,hrep,by rw [hout,hmap]⟩,by omega⟩
  | active oldBuckets newBuckets oldHash newHash banks =>
    rw [he] at hvalid hnormal
    obtain ⟨oldCapacity,newCapacity,old,new,hr,hmap,slack⟩:=hvalid
    cases edit with
    | put key value =>
      have hl:=WordHashLazyAPI.layout newCapacity newHash new banks.new hr.2.1
      have room : new.length<newCapacity := by rw [←hl.1];change 0<banks.old.count.val at hnormal;omega
      obtain ⟨_,_,_,reply,_,_,_⟩:=WordHashLazySchedule.put_admitted oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key value room
      have success : (WordHashLazySchedule.scheduledPut oldHash newHash banks key value).1=true := by
        simp only [WordHashLazySchedule.scheduledPut,reply,ite_true]
      obtain ⟨changedOld,changedNew,hrep,hout,hslack,hcalls⟩:=WordHashLazySchedule.scheduled_put oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key value hnormal slack
      have hnext : Valid (.active oldBuckets newBuckets oldHash newHash
          (WordHashLazySchedule.scheduledPut oldHash newHash banks key value).2.1) (effect contents (.put key value)) := by
        exact ⟨oldCapacity,newCapacity,changedOld,changedNew,hrep,by rw [hout,hmap];rfl,hslack⟩
      simp only [applyCore,he,success,ite_true]
      exact ⟨normalize_valid _ _ hnext,hcalls⟩
    | erase key =>
      obtain ⟨changedOld,changedNew,hrep,hout,hslack,hcalls⟩:=WordHashLazySchedule.scheduled_erase oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key slack
      have hnext : Valid (.active oldBuckets newBuckets oldHash newHash
          (WordHashLazySchedule.scheduledErase oldHash newHash banks key).1) (effect contents (.erase key)) := by
        exact ⟨oldCapacity,newCapacity,changedOld,changedNew,hrep,by rw [hout,hmap];rfl,hslack⟩
      simp only [applyCore,he,ite_true]
      exact ⟨normalize_valid _ _ hnext,hcalls⟩

end DynamicLexBFS.WordHashResizeMode
