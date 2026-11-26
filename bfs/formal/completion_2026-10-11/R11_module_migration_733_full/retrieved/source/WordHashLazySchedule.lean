module
public import WordHashLazyMigration
public import WordHashMigrationBatch

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLazySchedule
open WordHashLookupPacket WordHashGlobalBuild WordHashBoundedMap
open WordHashLazyMigration (Banks Rep run)
open WordHashMigration (unionView)

def put {width oldBuckets newBuckets : Nat} (oldHash : Word width → Fin oldBuckets)
    (newHash : Word width → Fin newBuckets) (banks : Banks width) (key value : Word width) : Bool × Banks width :=
  match WordHashLazyAPI.put banks.new newHash key value with
  | none => (false,banks)
  | some changed => (true,⟨WordHashLazyErase.erase banks.old oldHash key,changed⟩)

theorem put_rejected {width oldBuckets newBuckets : Nat} (oldHash : Word width → Fin oldBuckets)
    (newHash : Word width → Fin newBuckets) (banks : Banks width) (key value : Word width)
    (hr : WordHashLazyAPI.put banks.new newHash key value=none) :
    put oldHash newHash banks key value=(false,banks) := by simp only [put,hr]

theorem put_admitted {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (key value : Word width) (room : new.length<newCapacity) :
    ∃ changedOld changedNew,
      Rep oldHash newHash oldCapacity newCapacity changedOld changedNew (put oldHash newHash banks key value).2 ∧
      (put oldHash newHash banks key value).1=true ∧
      unionView changedOld changedNew=CertificateCellMap.put (unionView old new) key.val (some value.val) ∧
      (put oldHash newHash banks key value).2.old.count.val≤banks.old.count.val ∧
      (put oldHash newHash banks key value).2.old.count.val+(put oldHash newHash banks key value).2.new.count.val≤
        banks.old.count.val+banks.new.count.val+1 := by
  obtain ⟨updated,hput,hnew,newMap⟩:=WordHashLazyAPI.put_correct newCapacity newHash new banks.new hr.2.1 key value (Or.inr room)
  obtain ⟨changedOld,hold,oldMap⟩:=WordHashLazyAPI.erase_correct oldCapacity oldHash old banks.old hr.1 key
  let changedNew:=putRecords new key value
  have oldCount:=(WordHashLazyErase.metadata oldBuckets banks.old oldHash key hr.1.heads).2.1
  have lengthNew : changedNew.length≤new.length+1 := by
    dsimp only [changedNew,putRecords]
    cases view new key.val <;> simp
  have newLayout:=WordHashLazyAPI.layout newCapacity newHash changedNew updated hnew
  have oldLayout:=WordHashLazyAPI.layout newCapacity newHash new banks.new hr.2.1
  have newCount : updated.count.val≤banks.new.count.val+1 := by rw [newLayout.1,oldLayout.1];exact lengthNew
  have actual : put oldHash newHash banks key value=(true,⟨WordHashLazyErase.erase banks.old oldHash key,updated⟩) := by
    simp only [put,hput]
  rw [actual]
  refine ⟨changedOld,changedNew,⟨hold,hnew,?_⟩,rfl,?_,oldCount,by dsimp;omega⟩
  · intro query
    rw [oldMap,newMap]
    by_cases he : query=key.val
    · exact Or.inl (by simp only [CertificateCellMap.put,he,ite_true])
    · simpa only [CertificateCellMap.put,he,ite_false] using hr.2.2 query
  · funext query
    change (match view changedNew query with | some value => some value | none => view changedOld query)=_
    rw [oldMap,newMap]
    by_cases he : query=key.val
    · simp only [CertificateCellMap.put,he,ite_true]
    · simp only [CertificateCellMap.put,he,ite_false];rfl

def scheduledPut {width oldBuckets newBuckets : Nat} (oldHash : Word width → Fin oldBuckets)
    (newHash : Word width → Fin newBuckets) (banks : Banks width) (key value : Word width) : Bool × Banks width × Nat :=
  let edited:=put oldHash newHash banks key value
  if edited.1 then
    let moved:=run oldHash newHash 4 edited.2
    (true,moved.1,moved.2)
  else (false,banks,0)

theorem scheduled_put {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (key value : Word width) (active : 0<banks.old.count.val)
    (slack : 4*(banks.old.count.val+banks.new.count.val)+banks.old.count.val≤4*newCapacity) :
    ∃ changedOld changedNew,
      Rep oldHash newHash oldCapacity newCapacity changedOld changedNew (scheduledPut oldHash newHash banks key value).2.1 ∧
      unionView changedOld changedNew=CertificateCellMap.put (unionView old new) key.val (some value.val) ∧
      4*((scheduledPut oldHash newHash banks key value).2.1.old.count.val+
        (scheduledPut oldHash newHash banks key value).2.1.new.count.val)+
        (scheduledPut oldHash newHash banks key value).2.1.old.count.val≤4*newCapacity ∧
      (scheduledPut oldHash newHash banks key value).2.2≤4 := by
  have hl:=WordHashLazyAPI.layout newCapacity newHash new banks.new hr.2.1
  have room : new.length<newCapacity := by rw [←hl.1];omega
  obtain ⟨editedOld,editedNew,editedRep,reply,editedMap,oldBound,totalBound⟩:=put_admitted oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key value room
  have fits : (put oldHash newHash banks key value).2.old.count.val+(put oldHash newHash banks key value).2.new.count.val≤newCapacity := by omega
  obtain ⟨changedOld,changedNew,finalRep,finalMap,finalCount,calls,total⟩:=WordHashLazyMigration.batch_correct oldCapacity newCapacity oldBuckets newBuckets 4 oldHash newHash editedOld editedNew
    (put oldHash newHash banks key value).2 editedRep fits
  have finalSlack : 4*((run oldHash newHash 4 (put oldHash newHash banks key value).2).1.old.count.val+
      (run oldHash newHash 4 (put oldHash newHash banks key value).2).1.new.count.val)+
      (run oldHash newHash 4 (put oldHash newHash banks key value).2).1.old.count.val≤4*newCapacity := by
    rw [total,finalCount];omega
  have bounded : (run oldHash newHash 4 (put oldHash newHash banks key value).2).2≤4 := by
    rw [calls];exact Nat.min_le_left _ _
  simp only [scheduledPut,reply,ite_true]
  exact ⟨changedOld,changedNew,finalRep,finalMap.trans editedMap,finalSlack,bounded⟩

def erase {width oldBuckets newBuckets : Nat} (oldHash : Word width → Fin oldBuckets)
    (newHash : Word width → Fin newBuckets) (banks : Banks width) (key : Word width) : Banks width :=
  ⟨WordHashLazyErase.erase banks.old oldHash key,WordHashLazyErase.erase banks.new newHash key⟩

theorem erase_admitted {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks) (key : Word width) :
    ∃ changedOld changedNew,Rep oldHash newHash oldCapacity newCapacity changedOld changedNew (erase oldHash newHash banks key) ∧
      unionView changedOld changedNew=CertificateCellMap.put (unionView old new) key.val none ∧
      (erase oldHash newHash banks key).old.count.val≤banks.old.count.val ∧
      (erase oldHash newHash banks key).new.count.val≤banks.new.count.val := by
  obtain ⟨changedOld,hold,oldMap⟩:=WordHashLazyAPI.erase_correct oldCapacity oldHash old banks.old hr.1 key
  obtain ⟨changedNew,hnew,newMap⟩:=WordHashLazyAPI.erase_correct newCapacity newHash new banks.new hr.2.1 key
  have oldCount:=(WordHashLazyErase.metadata oldBuckets banks.old oldHash key hr.1.heads).2.1
  have newCount:=(WordHashLazyErase.metadata newBuckets banks.new newHash key hr.2.1.heads).2.1
  refine ⟨changedOld,changedNew,⟨hold,hnew,?_⟩,?_,oldCount,newCount⟩
  · intro query
    rw [oldMap,newMap]
    by_cases he : query=key.val
    · exact Or.inl (by simp only [CertificateCellMap.put,he,ite_true])
    · simpa only [CertificateCellMap.put,he,ite_false] using hr.2.2 query
  · funext query
    change (match view changedNew query with | some value => some value | none => view changedOld query)=_
    rw [oldMap,newMap]
    by_cases he : query=key.val
    · simp only [CertificateCellMap.put,he,ite_true]
    · simp only [CertificateCellMap.put,he,ite_false];rfl

def scheduledErase {width oldBuckets newBuckets : Nat} (oldHash : Word width → Fin oldBuckets)
    (newHash : Word width → Fin newBuckets) (banks : Banks width) (key : Word width) : Banks width × Nat :=
  run oldHash newHash 4 (erase oldHash newHash banks key)

theorem scheduled_erase {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks) (key : Word width)
    (slack : 4*(banks.old.count.val+banks.new.count.val)+banks.old.count.val≤4*newCapacity) :
    ∃ changedOld changedNew,
      Rep oldHash newHash oldCapacity newCapacity changedOld changedNew (scheduledErase oldHash newHash banks key).1 ∧
      unionView changedOld changedNew=CertificateCellMap.put (unionView old new) key.val none ∧
      4*((scheduledErase oldHash newHash banks key).1.old.count.val+
        (scheduledErase oldHash newHash banks key).1.new.count.val)+
        (scheduledErase oldHash newHash banks key).1.old.count.val≤4*newCapacity ∧
      (scheduledErase oldHash newHash banks key).2≤4 := by
  obtain ⟨editedOld,editedNew,editedRep,editedMap,oldBound,newBound⟩:=erase_admitted oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key
  have fits : (erase oldHash newHash banks key).old.count.val+(erase oldHash newHash banks key).new.count.val≤newCapacity := by omega
  obtain ⟨changedOld,changedNew,finalRep,finalMap,finalCount,calls,total⟩:=WordHashLazyMigration.batch_correct oldCapacity newCapacity oldBuckets newBuckets 4 oldHash newHash editedOld editedNew
    (erase oldHash newHash banks key) editedRep fits
  have finalSlack : 4*((run oldHash newHash 4 (erase oldHash newHash banks key)).1.old.count.val+
      (run oldHash newHash 4 (erase oldHash newHash banks key)).1.new.count.val)+
      (run oldHash newHash 4 (erase oldHash newHash banks key)).1.old.count.val≤4*newCapacity := by
    rw [total,finalCount];omega
  have bounded : (run oldHash newHash 4 (erase oldHash newHash banks key)).2≤4 := by
    rw [calls];exact Nat.min_le_left _ _
  exact ⟨changedOld,changedNew,finalRep,finalMap.trans editedMap,finalSlack,bounded⟩

abbrev target := WordHashMigrationBatch.target

theorem selected_slack (count capacity destination : Nat)
    (selected : target count capacity=some destination) : 4*count+count≤4*destination := by
  by_cases full : count=capacity
  · simp only [target,WordHashMigrationBatch.target,full,ite_true] at selected
    have hd : destination=max 4 (2*capacity) := (Option.some.inj selected).symm
    have hb : 2*capacity≤destination := by rw [hd];exact Nat.le_max_right _ _
    omega
  · by_cases light : 8≤capacity ∧ 4*count≤capacity
    · simp only [target,WordHashMigrationBatch.target,full,light,ite_false] at selected
      have hd : destination=capacity/2 := (Option.some.inj selected).symm
      omega
    · simp only [target,WordHashMigrationBatch.target,full,light,ite_false] at selected
      cases selected

def begin {width : Nat} (state : WordHashLazyBank.State width)
    (values owners directory data : Array (Word width)) : Option (Banks width) :=
  match target state.count.val (state.data.size/4) with
  | none => none
  | some capacity =>
    if values.size=capacity ∧ owners.size=capacity ∧ directory.size=capacity ∧ data.size=4*capacity ∧
        5*(capacity+1)+1<2^width then
      some (WordHashLazyMigration.start state values owners directory data)
    else none

theorem begin_correct {width : Nat} (oldCapacity newCapacity oldBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newCapacity)
    (old : List (Entry width)) (state : WordHashLazyBank.State width)
    (hr : WordHashLazyAPI.Rep oldHash oldCapacity old state)
    (values owners directory data : Array (Word width))
    (hv : values.size=newCapacity) (ho : owners.size=newCapacity) (hdir : directory.size=newCapacity)
    (hd : data.size=4*newCapacity) (hp : 5*(newCapacity+1)+1<2^width)
    (selected : target state.count.val oldCapacity=some newCapacity) :
    begin state values owners directory data=some (WordHashLazyMigration.start state values owners directory data) ∧
      Rep oldHash newHash oldCapacity newCapacity old [] (WordHashLazyMigration.start state values owners directory data) ∧
      4*((WordHashLazyMigration.start state values owners directory data).old.count.val+
        (WordHashLazyMigration.start state values owners directory data).new.count.val)+
        (WordHashLazyMigration.start state values owners directory data).old.count.val≤4*newCapacity := by
  have hl:=(WordHashLazyAPI.layout oldCapacity oldHash old state hr).2.2
  have hstart:=WordHashLazyMigration.start_correct oldCapacity newCapacity oldBuckets newCapacity oldHash newHash old state hr
    values owners directory data hv ho hdir hd (by omega) hp
  have hslack:=selected_slack state.count.val oldCapacity newCapacity selected
  refine ⟨?_,hstart.1,?_⟩
  · unfold begin
    rw [hl,selected]
    simp only []
    rw [ite_eq_left ⟨hv,ho,hdir,hd,hp⟩]
  · change 4*(state.count.val+(word width 0).val)+state.count.val≤4*newCapacity
    simpa only [word_value width 0 (Nat.two_pow_pos width),Nat.add_zero] using hslack

theorem begin_unselected {width : Nat} (state : WordHashLazyBank.State width)
    (values owners directory data : Array (Word width))
    (selected : target state.count.val (state.data.size/4)=none) : begin state values owners directory data=none := by
  simp only [begin,selected]

end DynamicLexBFS.WordHashLazySchedule
