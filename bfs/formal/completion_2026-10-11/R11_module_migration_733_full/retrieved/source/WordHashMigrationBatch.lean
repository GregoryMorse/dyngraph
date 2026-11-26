module
public import WordHashMigration

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashMigrationBatch
open WordHashLookupPacket WordHashGlobalBuild WordHashMigration

-- The second result counts actual calls to transfer, not complete RAM work.
-- A fixed fuel budget performs no whole-bank scan and stops when old is empty.
def run {width oldBuckets newBuckets : Nat} (oldHash : Word width → Fin oldBuckets)
    (newHash : Word width → Fin newBuckets) : Nat → Banks width → Banks width × Nat
  | 0,banks => (banks,0)
  | fuel+1,banks =>
    if banks.old.count.val=0 then (banks,0) else
      let remaining:=run oldHash newHash fuel (transfer oldHash newHash banks)
      (remaining.1,remaining.2+1)

theorem correct (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (fuel : Nat) (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (fits : banks.old.count.val+banks.new.count.val≤newCapacity) :
    ∃ changedOld changedNew,
      Rep oldHash newHash oldCapacity newCapacity changedOld changedNew (run oldHash newHash fuel banks).1 ∧
      unionView changedOld changedNew=unionView old new ∧
      (run oldHash newHash fuel banks).1.old.count.val=banks.old.count.val-fuel ∧
      (run oldHash newHash fuel banks).2=min fuel banks.old.count.val ∧
      (run oldHash newHash fuel banks).1.old.count.val+(run oldHash newHash fuel banks).1.new.count.val=
        banks.old.count.val+banks.new.count.val := by
  induction fuel generalizing old new banks with
  | zero => exact ⟨old,new,hr,rfl,by simp [run],by simp [run],rfl⟩
  | succ fuel ih =>
    by_cases hz : banks.old.count.val=0
    · refine ⟨old,new,?_,rfl,?_,?_,?_⟩
      · simpa only [run,hz,ite_true] using hr
      · simp only [run,hz,ite_true,Nat.zero_sub]
      · simp only [run,hz,ite_true,Nat.min_zero]
      · simp only [run,hz,ite_true]
    · have positive : 0<banks.old.count.val := by omega
      have progress:=transfer_progress width oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr positive fits
      obtain ⟨nextOld,nextNew,nextRep,nextMap⟩:=transfer_preserves width oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr
      have nextFits : (transfer oldHash newHash banks).old.count.val+(transfer oldHash newHash banks).new.count.val≤newCapacity := by rw [progress.2.2];exact fits
      obtain ⟨changedOld,changedNew,lastRep,lastMap,lastCount,lastCalls,lastTotal⟩:=ih nextOld nextNew (transfer oldHash newHash banks) nextRep nextFits
      have oldCount : banks.old.count.val=(transfer oldHash newHash banks).old.count.val+1 := progress.1.symm
      refine ⟨changedOld,changedNew,?_,lastMap.trans nextMap,?_,?_,?_⟩
      · simpa only [run,hz,ite_false] using lastRep
      · simp only [run,hz,ite_false,lastCount]
        omega
      · simp only [run,hz,ite_false,lastCalls]
        omega
      · simpa only [run,hz,ite_false] using lastTotal.trans progress.2.2

theorem completed (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (fuel : Nat) (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (fits : banks.old.count.val+banks.new.count.val≤newCapacity) (enough : banks.old.count.val≤fuel) :
    ∃ changedNew,
      WordHashDenseBank.Rep newHash newCapacity changedNew (run oldHash newHash fuel banks).1.new ∧
      WordHashBoundedMap.view changedNew=unionView old new ∧
      (run oldHash newHash fuel banks).1.old.count.val=0 ∧
      (run oldHash newHash fuel banks).2=banks.old.count.val := by
  obtain ⟨changedOld,changedNew,hrep,hmap,hcount,hcalls,_⟩:=correct width oldCapacity newCapacity oldBuckets newBuckets oldHash newHash fuel old new banks hr fits
  have empty : (run oldHash newHash fuel banks).1.old.count.val=0 := by rw [hcount];omega
  have layout:=WordHashBoundedAPI.layout width oldCapacity oldBuckets oldHash changedOld _ hrep.1
  have oldEmpty : changedOld=[] := List.eq_nil_of_length_eq_zero (by rw [←layout.1];exact empty)
  have newOnly : unionView changedOld changedNew=WordHashBoundedMap.view changedNew := by
    rw [oldEmpty]
    funext key
    change (match WordHashBoundedMap.view changedNew key with | some value => some value | none => none)=_
    cases WordHashBoundedMap.view changedNew key <;> rfl
  refine ⟨changedNew,hrep.2.1,newOnly.symm.trans hmap,empty,?_⟩
  rw [hcalls,Nat.min_eq_right enough]

def put {width oldBuckets newBuckets : Nat} (oldHash : Word width → Fin oldBuckets)
    (newHash : Word width → Fin newBuckets) (banks : Banks width) (key value : Nat) :
    WordHashMixedHistory.Reply × Banks width :=
  match WordHashBoundedAPI.putNat banks.new newHash key value with
  | .error error => (.reject error,banks)
  | .ok changed => (.done,⟨(WordHashEraseAPI.eraseNat banks.old oldHash key).2,changed⟩)

theorem put_admitted (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (key value : Nat) (hk : key<2^width) (hv : value<2^width) (room : new.length<newCapacity) :
    ∃ changedOld changedNew,
      Rep oldHash newHash oldCapacity newCapacity changedOld changedNew (put oldHash newHash banks key value).2 ∧
      (put oldHash newHash banks key value).1=.done ∧
      unionView changedOld changedNew=CertificateCellMap.put (unionView old new) key (some value) ∧
      (put oldHash newHash banks key value).2.old.count.val≤banks.old.count.val ∧
      (put oldHash newHash banks key value).2.old.count.val+(put oldHash newHash banks key value).2.new.count.val≤
        banks.old.count.val+banks.new.count.val+1 := by
  obtain ⟨updated,hput,hnew,hnewMap⟩:=WordHashBoundedAPI.correct width newCapacity newBuckets newHash new banks.new hr.2.1 key value ⟨hk,hv,Or.inr room⟩
  obtain ⟨changedOld,hold,_,holdMap⟩:=WordHashEraseAPI.admitted width oldCapacity oldBuckets oldHash old banks.old hr.1 key hk
  let changedNew:=WordHashBoundedMap.putRecords new (word width key) (word width value)
  have oldMap : WordHashBoundedMap.view changedOld=CertificateCellMap.put (WordHashBoundedMap.view old) key none := by
    have he : WordHashBoundedAPI.lookupNat (WordHashEraseAPI.eraseNat banks.old oldHash key).2 oldHash=WordHashBoundedMap.view changedOld := by
      funext query;exact WordHashBoundedAPI.query width oldCapacity oldBuckets oldHash changedOld _ hold query
    exact he.symm.trans holdMap
  have newMap : WordHashBoundedMap.view changedNew=CertificateCellMap.put (WordHashBoundedMap.view new) key (some value) := by
    have he : WordHashBoundedAPI.lookupNat updated newHash=WordHashBoundedMap.view changedNew := by
      funext query;exact WordHashBoundedAPI.query width newCapacity newBuckets newHash changedNew updated hnew query
    exact he.symm.trans hnewMap
  have oldCount : (WordHashEraseAPI.eraseNat banks.old oldHash key).2.count.val≤banks.old.count.val := by
    by_cases hm : WordHashBoundedMap.view old key=none
    · rw [WordHashEraseAPI.miss width oldCapacity oldBuckets oldHash old banks.old hr.1 key hk hm]
      exact Nat.le_refl _
    · have he:=WordHashEraseHistory.erase_room width oldCapacity oldBuckets oldHash old banks.old hr.1 key hk hm
      omega
  have lengthNew : changedNew.length≤new.length+1 := by
    dsimp only [changedNew,WordHashBoundedMap.putRecords]
    cases WordHashBoundedMap.view new (word width key).val <;> simp
  have newLayout:=WordHashBoundedAPI.layout width newCapacity newBuckets newHash changedNew updated hnew
  have oldLayout:=WordHashBoundedAPI.layout width newCapacity newBuckets newHash new banks.new hr.2.1
  have newCount : updated.count.val≤banks.new.count.val+1 := by rw [newLayout.1,oldLayout.1];exact lengthNew
  have actual : put oldHash newHash banks key value=(.done,⟨(WordHashEraseAPI.eraseNat banks.old oldHash key).2,updated⟩) := by simp only [put,hput]
  rw [actual]
  refine ⟨changedOld,changedNew,⟨hold,hnew,?_⟩,rfl,?_,oldCount,by dsimp;omega⟩
  · intro query
    rw [oldMap,newMap]
    by_cases he : query=key
    · exact Or.inl (by simp only [CertificateCellMap.put,he,ite_true])
    · simpa only [CertificateCellMap.put,he,ite_false] using hr.2.2 query
  · funext query
    change (match WordHashBoundedMap.view changedNew query with | some value => some value | none => WordHashBoundedMap.view changedOld query)=_
    rw [oldMap,newMap]
    by_cases he : query=key
    · simp only [CertificateCellMap.put,he,ite_true]
    · simp only [CertificateCellMap.put,he,ite_false]
      rfl

def scheduledPut {width oldBuckets newBuckets : Nat} (oldHash : Word width → Fin oldBuckets)
    (newHash : Word width → Fin newBuckets) (banks : Banks width) (key value : Nat) :
    WordHashMixedHistory.Reply × Banks width × Nat :=
  let edited:=put oldHash newHash banks key value
  match edited.1 with
  | .done => let moved:=run oldHash newHash 4 edited.2;(.done,moved.1,moved.2)
  | _ => (edited.1,banks,0)

theorem scheduled_put (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (key value : Nat) (hk : key<2^width) (hv : value<2^width)
    (active : 0<banks.old.count.val)
    (slack : 4*(banks.old.count.val+banks.new.count.val)+banks.old.count.val≤4*newCapacity) :
    ∃ changedOld changedNew,
      Rep oldHash newHash oldCapacity newCapacity changedOld changedNew (scheduledPut oldHash newHash banks key value).2.1 ∧
      unionView changedOld changedNew=CertificateCellMap.put (unionView old new) key (some value) ∧
      4*((scheduledPut oldHash newHash banks key value).2.1.old.count.val+
        (scheduledPut oldHash newHash banks key value).2.1.new.count.val)+
        (scheduledPut oldHash newHash banks key value).2.1.old.count.val≤4*newCapacity ∧
      (scheduledPut oldHash newHash banks key value).2.2≤4 := by
  have layout:=WordHashBoundedAPI.layout width newCapacity newBuckets newHash new banks.new hr.2.1
  have room : new.length<newCapacity := by rw [←layout.1];omega
  obtain ⟨editedOld,editedNew,editedRep,reply,editedMap,oldBound,totalBound⟩:=put_admitted width oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key value hk hv room
  have fits : (put oldHash newHash banks key value).2.old.count.val+(put oldHash newHash banks key value).2.new.count.val≤newCapacity := by omega
  obtain ⟨changedOld,changedNew,finalRep,finalMap,finalCount,calls,total⟩:=correct width oldCapacity newCapacity oldBuckets newBuckets oldHash newHash 4 editedOld editedNew (put oldHash newHash banks key value).2 editedRep fits
  have finalSlack : 4*((run oldHash newHash 4 (put oldHash newHash banks key value).2).1.old.count.val+
      (run oldHash newHash 4 (put oldHash newHash banks key value).2).1.new.count.val)+
      (run oldHash newHash 4 (put oldHash newHash banks key value).2).1.old.count.val≤4*newCapacity := by
    rw [total,finalCount]
    omega
  have bounded : (run oldHash newHash 4 (put oldHash newHash banks key value).2).2≤4 := by rw [calls];exact Nat.min_le_left _ _
  simp only [scheduledPut,reply]
  exact ⟨changedOld,changedNew,finalRep,finalMap.trans editedMap,finalSlack,bounded⟩

theorem erased_count_le (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : WordHashDenseBank.Rep hash capacity records stored) (key : Nat) (hk : key<2^width) :
    (WordHashEraseAPI.eraseNat stored hash key).2.count.val≤stored.count.val := by
  by_cases hm : WordHashBoundedMap.view records key=none
  · rw [WordHashEraseAPI.miss width capacity buckets hash records stored hr key hk hm]
    exact Nat.le_refl _
  · have he:=WordHashEraseHistory.erase_room width capacity buckets hash records stored hr key hk hm
    omega

def erase {width oldBuckets newBuckets : Nat} (oldHash : Word width → Fin oldBuckets)
    (newHash : Word width → Fin newBuckets) (banks : Banks width) (key : Nat) :
    WordHashMixedHistory.Reply × Banks width :=
  if key<2^width then
    (.done,⟨(WordHashEraseAPI.eraseNat banks.old oldHash key).2,(WordHashEraseAPI.eraseNat banks.new newHash key).2⟩)
  else (.reject .outOfRange,banks)

theorem erase_admitted (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks) (key : Nat) (hk : key<2^width) :
    ∃ changedOld changedNew,
      Rep oldHash newHash oldCapacity newCapacity changedOld changedNew (erase oldHash newHash banks key).2 ∧
      (erase oldHash newHash banks key).1=.done ∧
      unionView changedOld changedNew=CertificateCellMap.put (unionView old new) key none ∧
      (erase oldHash newHash banks key).2.old.count.val≤banks.old.count.val ∧
      (erase oldHash newHash banks key).2.new.count.val≤banks.new.count.val := by
  obtain ⟨changedOld,hold,_,holdMap⟩:=WordHashEraseAPI.admitted width oldCapacity oldBuckets oldHash old banks.old hr.1 key hk
  obtain ⟨changedNew,hnew,_,hnewMap⟩:=WordHashEraseAPI.admitted width newCapacity newBuckets newHash new banks.new hr.2.1 key hk
  have oldMap : WordHashBoundedMap.view changedOld=CertificateCellMap.put (WordHashBoundedMap.view old) key none := by
    have he : WordHashBoundedAPI.lookupNat (WordHashEraseAPI.eraseNat banks.old oldHash key).2 oldHash=WordHashBoundedMap.view changedOld := by
      funext query;exact WordHashBoundedAPI.query width oldCapacity oldBuckets oldHash changedOld _ hold query
    exact he.symm.trans holdMap
  have newMap : WordHashBoundedMap.view changedNew=CertificateCellMap.put (WordHashBoundedMap.view new) key none := by
    have he : WordHashBoundedAPI.lookupNat (WordHashEraseAPI.eraseNat banks.new newHash key).2 newHash=WordHashBoundedMap.view changedNew := by
      funext query;exact WordHashBoundedAPI.query width newCapacity newBuckets newHash changedNew _ hnew query
    exact he.symm.trans hnewMap
  have oldCount:=erased_count_le width oldCapacity oldBuckets oldHash old banks.old hr.1 key hk
  have newCount:=erased_count_le width newCapacity newBuckets newHash new banks.new hr.2.1 key hk
  simp only [erase,hk,ite_true]
  refine ⟨changedOld,changedNew,⟨hold,hnew,?_⟩,True.intro,?_,oldCount,newCount⟩
  · intro query
    rw [oldMap,newMap]
    by_cases he : query=key
    · exact Or.inl (by simp only [CertificateCellMap.put,he,ite_true])
    · simpa only [CertificateCellMap.put,he,ite_false] using hr.2.2 query
  · funext query
    change (match WordHashBoundedMap.view changedNew query with | some value => some value | none => WordHashBoundedMap.view changedOld query)=_
    rw [oldMap,newMap]
    by_cases he : query=key
    · simp only [CertificateCellMap.put,he,ite_true]
    · simp only [CertificateCellMap.put,he,ite_false]
      rfl

def scheduledErase {width oldBuckets newBuckets : Nat} (oldHash : Word width → Fin oldBuckets)
    (newHash : Word width → Fin newBuckets) (banks : Banks width) (key : Nat) :
    WordHashMixedHistory.Reply × Banks width × Nat :=
  let edited:=erase oldHash newHash banks key
  match edited.1 with
  | .done => let moved:=run oldHash newHash 4 edited.2;(.done,moved.1,moved.2)
  | _ => (edited.1,banks,0)

theorem scheduled_erase (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks) (key : Nat) (hk : key<2^width)
    (slack : 4*(banks.old.count.val+banks.new.count.val)+banks.old.count.val≤4*newCapacity) :
    ∃ changedOld changedNew,
      Rep oldHash newHash oldCapacity newCapacity changedOld changedNew (scheduledErase oldHash newHash banks key).2.1 ∧
      unionView changedOld changedNew=CertificateCellMap.put (unionView old new) key none ∧
      4*((scheduledErase oldHash newHash banks key).2.1.old.count.val+
        (scheduledErase oldHash newHash banks key).2.1.new.count.val)+
        (scheduledErase oldHash newHash banks key).2.1.old.count.val≤4*newCapacity ∧
      (scheduledErase oldHash newHash banks key).2.2≤4 := by
  obtain ⟨editedOld,editedNew,editedRep,reply,editedMap,oldBound,newBound⟩:=erase_admitted width oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key hk
  have fits : (erase oldHash newHash banks key).2.old.count.val+(erase oldHash newHash banks key).2.new.count.val≤newCapacity := by omega
  obtain ⟨changedOld,changedNew,finalRep,finalMap,finalCount,calls,total⟩:=correct width oldCapacity newCapacity oldBuckets newBuckets oldHash newHash 4 editedOld editedNew (erase oldHash newHash banks key).2 editedRep fits
  have finalSlack : 4*((run oldHash newHash 4 (erase oldHash newHash banks key).2).1.old.count.val+
      (run oldHash newHash 4 (erase oldHash newHash banks key).2).1.new.count.val)+
      (run oldHash newHash 4 (erase oldHash newHash banks key).2).1.old.count.val≤4*newCapacity := by
    rw [total,finalCount]
    omega
  have bounded : (run oldHash newHash 4 (erase oldHash newHash banks key).2).2≤4 := by rw [calls];exact Nat.min_le_left _ _
  simp only [scheduledErase,reply]
  exact ⟨changedOld,changedNew,finalRep,finalMap.trans editedMap,finalSlack,bounded⟩

def target (count capacity : Nat) : Option Nat :=
  if count=capacity then some (max 4 (2*capacity))
  else if 8≤capacity ∧ 4*count≤capacity then some (capacity/2) else none

theorem growth_entry (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (empty : banks.new.count.val=0) (chosen : newCapacity=max 4 (2*oldCapacity)) :
    4*(banks.old.count.val+banks.new.count.val)+banks.old.count.val≤4*newCapacity := by
  have layout:=WordHashBoundedAPI.layout width oldCapacity oldBuckets oldHash old banks.old hr.1
  have bound : banks.old.count.val≤oldCapacity := by rw [layout.1];exact layout.2.2
  have destination : 2*oldCapacity≤newCapacity := by rw [chosen];exact Nat.le_max_right _ _
  omega

theorem shrink_entry (width oldCapacity newCapacity : Nat)
    (banks : Banks width) (empty : banks.new.count.val=0)
    (light : 4*banks.old.count.val≤oldCapacity) (chosen : newCapacity=oldCapacity/2) :
    4*(banks.old.count.val+banks.new.count.val)+banks.old.count.val≤4*newCapacity := by
  rw [empty,chosen]
  omega

theorem selected_entry (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (empty : banks.new.count.val=0)
    (selected : target banks.old.count.val oldCapacity=some newCapacity) :
    4*(banks.old.count.val+banks.new.count.val)+banks.old.count.val≤4*newCapacity := by
  by_cases full : banks.old.count.val=oldCapacity
  · simp only [target,full,ite_true] at selected
    have chosen : newCapacity=max 4 (2*oldCapacity) := (Option.some.inj selected).symm
    exact growth_entry width oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr empty chosen
  · by_cases light : 8≤oldCapacity ∧ 4*banks.old.count.val≤oldCapacity
    · simp only [target,full,light,ite_false] at selected
      have chosen : newCapacity=oldCapacity/2 := (Option.some.inj selected).symm
      exact shrink_entry width oldCapacity newCapacity banks empty light.2 chosen
    · simp only [target,full,light,ite_false] at selected
      cases selected

def retire {width : Nat} (banks : Banks width) : Option (WordHashGlobalTable.Table width) :=
  if banks.old.count.val=0 then some banks.new else none

-- Logical retirement returns only the destination bank. This statement
-- does not by itself account for allocator release or caller aliases.
theorem retire_correct (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks) (empty : banks.old.count.val=0) :
    retire banks=some banks.new ∧ WordHashDenseBank.Rep newHash newCapacity new banks.new ∧
      WordHashBoundedAPI.lookupNat banks.new newHash=unionView old new := by
  have layout:=WordHashBoundedAPI.layout width oldCapacity oldBuckets oldHash old banks.old hr.1
  have oldEmpty : old=[] := List.eq_nil_of_length_eq_zero (by rw [←layout.1];exact empty)
  refine ⟨by simp only [retire,empty,ite_true],hr.2.1,?_⟩
  funext key
  rw [WordHashBoundedAPI.query width newCapacity newBuckets newHash new banks.new hr.2.1 key,oldEmpty]
  change WordHashBoundedMap.view new key=(match WordHashBoundedMap.view new key with | some value => some value | none => none)
  cases WordHashBoundedMap.view new key <;> rfl

end DynamicLexBFS.WordHashMigrationBatch
