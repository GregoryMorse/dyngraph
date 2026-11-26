module
public import WordHashLazyAPI
public import WordHashMigration

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLazyMigration
open WordHashLookupPacket WordHashGlobalBuild WordHashBoundedMap
open WordHashMigration (unionView)

structure Banks (width : Nat) where
  old : WordHashLazyBank.State width
  new : WordHashLazyBank.State width

def Rep {width oldBuckets newBuckets : Nat}
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (oldCapacity newCapacity : Nat) (old new : List (Entry width)) (banks : Banks width) : Prop :=
  WordHashLazyAPI.Rep oldHash oldCapacity old banks.old ∧
  WordHashLazyAPI.Rep newHash newCapacity new banks.new ∧
  ∀ key,view old key=none ∨ view new key=none

def transfer {width oldBuckets newBuckets : Nat} (oldHash : Word width → Fin oldBuckets)
    (newHash : Word width → Fin newBuckets) (banks : Banks width) : Banks width :=
  match WordHashLazyBank.load banks.old banks.old.count with
  | none => banks
  | some record =>
    match WordHashLazyAPI.put banks.new newHash record.key record.value with
    | none => banks
    | some changed => ⟨WordHashLazyErase.erase banks.old oldHash record.key,changed⟩

theorem tail_pair {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : WordHashLazyBank.State width)
    (hr : WordHashLazyAPI.Rep hash capacity records state) (record : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyBank.load state state.count=some record) : (record.key,record.value)∈records := by
  have hread : WordHashLookupArray.read (WordHashLazyBank.project buckets state).data state.count=some record := by
    rw [←WordHashLazyBank.load_refinement buckets state];exact hs
  have hz : state.count.val≠0 := (WordHashPackedErase.read_some width _ state.count record hread).1
  have hrow : ((WordHashLazyBank.project buckets state).data[state.count.val-1]?).getD none=some record := by
    simpa only [WordHashLookupArray.read,hz,ite_false] using hread
  exact WordHashDenseCompact.stored_pair width capacity buckets hash records _ hr.model hr.keys _ record hrow

theorem tail_exists {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : WordHashLazyBank.State width)
    (hr : WordHashLazyAPI.Rep hash capacity records state) (hp : 0<state.count.val) :
    ∃ record,WordHashLazyBank.load state state.count=some record := by
  obtain ⟨record,hrow⟩:=WordHashDenseOccupancy.last width capacity buckets hash records _ hr.model hr.nodup hp
  refine ⟨record,?_⟩
  rw [WordHashLazyBank.load_refinement buckets state]
  simp only [WordHashLookupArray.read,show state.count.val≠0 by omega,ite_false]
  exact hrow

theorem tail_views {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (record : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyBank.load banks.old banks.old.count=some record) :
    view old record.key.val=some record.value.val ∧ view new record.key.val=none := by
  have pair:=tail_pair oldCapacity oldBuckets oldHash old banks.old hr.1 record hs
  have hp : (record.key.val,record.value.val)∈WordHashLogicalRecords.logical old := List.mem_map.mpr ⟨_,pair,rfl⟩
  have hit : view old record.key.val=some record.value.val :=
    (WordHashLogicalRecords.lookup_member _ record.key.val record.value.val hr.1.nodup).mpr hp
  refine ⟨hit,?_⟩
  rcases hr.2.2 record.key.val with he | he
  · rw [hit] at he;cases he
  · exact he

theorem transfer_hit {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (record : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyBank.load banks.old banks.old.count=some record) (room : new.length<newCapacity) :
    ∃ changedOld changedNew,Rep oldHash newHash oldCapacity newCapacity changedOld changedNew
        (transfer oldHash newHash banks) ∧ unionView changedOld changedNew=unionView old new := by
  have views:=tail_views oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr record hs
  obtain ⟨updated,hput,hnew,newView⟩:=WordHashLazyAPI.put_correct newCapacity newHash new banks.new hr.2.1
    record.key record.value (Or.inr room)
  obtain ⟨changedOld,hold,oldView⟩:=WordHashLazyAPI.erase_correct oldCapacity oldHash old banks.old hr.1 record.key
  let changedNew:=putRecords new record.key record.value
  have actual : transfer oldHash newHash banks=⟨WordHashLazyErase.erase banks.old oldHash record.key,updated⟩ := by
    simp only [transfer,hs,hput]
  rw [actual]
  refine ⟨changedOld,changedNew,⟨hold,hnew,?_⟩,?_⟩
  · intro key
    rw [oldView,newView]
    by_cases he : key=record.key.val
    · exact Or.inl (by simp only [CertificateCellMap.put,he,ite_true])
    · simpa only [CertificateCellMap.put,he,ite_false] using hr.2.2 key
  · funext key
    change (match view changedNew key with | some value => some value | none => view changedOld key)=
      match view new key with | some value => some value | none => view old key
    rw [oldView,newView]
    by_cases he : key=record.key.val
    · subst key
      simp only [CertificateCellMap.put,ite_true,views.1,views.2]
    · simp only [CertificateCellMap.put,he,ite_false]

theorem transfer_counts {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (record : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyBank.load banks.old banks.old.count=some record) (room : new.length<newCapacity) :
    (transfer oldHash newHash banks).old.count.val+1=banks.old.count.val ∧
      (transfer oldHash newHash banks).new.count.val=banks.new.count.val+1 ∧
      (transfer oldHash newHash banks).old.count.val+(transfer oldHash newHash banks).new.count.val=
        banks.old.count.val+banks.new.count.val := by
  have views:=tail_views oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr record hs
  obtain ⟨updated,hput,hnew,_⟩:=WordHashLazyAPI.put_correct newCapacity newHash new banks.new hr.2.1 record.key record.value (Or.inr room)
  have oldHit : view old record.key.val≠none := by rw [views.1];intro he;cases he
  have erased:=WordHashLazyAPI.erase_hit_count oldCapacity oldHash old banks.old hr.1 record.key oldHit
  have oldLayout:=WordHashLazyAPI.layout newCapacity newHash new banks.new hr.2.1
  have newLayout:=WordHashLazyAPI.layout newCapacity newHash _ updated hnew
  have fresh : updated.count.val=banks.new.count.val+1 := by
    rw [newLayout.1,putRecords,views.2,List.length_cons,oldLayout.1]
  simp only [transfer,hs,hput]
  exact ⟨erased,fresh,by omega⟩

theorem transfer_preserves {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks) :
    ∃ changedOld changedNew,Rep oldHash newHash oldCapacity newCapacity changedOld changedNew
        (transfer oldHash newHash banks) ∧ unionView changedOld changedNew=unionView old new := by
  cases hs : WordHashLazyBank.load banks.old banks.old.count with
  | none => simp only [transfer,hs];exact ⟨old,new,hr,rfl⟩
  | some record =>
    by_cases room : new.length<newCapacity
    · exact transfer_hit oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr record hs room
    · have views:=tail_views oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr record hs
      have hb:=hr.2.1.model.count_le
      have hl:=hr.2.1.model.count_eq
      have hf : new.length=newCapacity := by omega
      have rejected:=WordHashLazyAPI.full newCapacity newHash new banks.new hr.2.1 record.key record.value views.2 hf
      simp only [transfer,hs,rejected];exact ⟨old,new,hr,rfl⟩

theorem transfer_progress {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (positive : 0<banks.old.count.val) (fits : banks.old.count.val+banks.new.count.val≤newCapacity) :
    (transfer oldHash newHash banks).old.count.val+1=banks.old.count.val ∧
      (transfer oldHash newHash banks).new.count.val=banks.new.count.val+1 ∧
      (transfer oldHash newHash banks).old.count.val+(transfer oldHash newHash banks).new.count.val=
        banks.old.count.val+banks.new.count.val := by
  obtain ⟨record,hs⟩:=tail_exists oldCapacity oldBuckets oldHash old banks.old hr.1 positive
  have hl:=WordHashLazyAPI.layout newCapacity newHash new banks.new hr.2.1
  have room : new.length<newCapacity := by rw [←hl.1];omega
  exact transfer_counts oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr record hs room

def start {width : Nat} (old : WordHashLazyBank.State width)
    (values owners directory data : Array (Word width)) : Banks width :=
  ⟨old,WordHashLazyBank.start values owners directory data⟩

theorem start_correct {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old : List (Entry width)) (state : WordHashLazyBank.State width)
    (hr : WordHashLazyAPI.Rep oldHash oldCapacity old state)
    (values owners directory data : Array (Word width))
    (hv : values.size=newBuckets) (ho : owners.size=newBuckets) (hdir : directory.size=newBuckets)
    (hd : data.size=4*newCapacity) (hb : newBuckets<2^width)
    (hp : 5*(newCapacity+1)+1<2^width) :
    Rep oldHash newHash oldCapacity newCapacity old [] (start state values owners directory data) ∧
      unionView old []=view old := by
  refine ⟨⟨hr,WordHashLazyAPI.initial newCapacity newBuckets newHash values owners directory data hv ho hdir hd hb hr.width_bound hp,?_⟩,rfl⟩
  intro key;exact Or.inr rfl

def run {width oldBuckets newBuckets : Nat} (oldHash : Word width → Fin oldBuckets)
    (newHash : Word width → Fin newBuckets) : Nat → Banks width → Banks width × Nat
  | 0,banks => (banks,0)
  | fuel+1,banks =>
    if banks.old.count.val=0 then (banks,0) else
      let tail:=run oldHash newHash fuel (transfer oldHash newHash banks)
      (tail.1,tail.2+1)

theorem batch_correct {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets fuel : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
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
  | zero => exact ⟨old,new,hr,rfl,by simp only [run,Nat.sub_zero],by simp only [run,Nat.zero_min],rfl⟩
  | succ fuel ih =>
    by_cases hz : banks.old.count.val=0
    · simp only [run,hz,ite_true]
      exact ⟨old,new,hr,rfl,by omega,by omega,True.intro⟩
    · have hp : 0<banks.old.count.val := by omega
      obtain ⟨middleOld,middleNew,hmiddle,hunion⟩:=transfer_preserves oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr
      have hc:=transfer_progress oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr hp fits
      obtain ⟨changedOld,changedNew,hrep,hview,hcount,hcalls,htotal⟩:=ih middleOld middleNew
        (transfer oldHash newHash banks) hmiddle (by rw [hc.2.2];exact fits)
      simp only [run,hz,ite_false]
      refine ⟨changedOld,changedNew,hrep,hview.trans hunion,?_,?_,?_⟩
      · have hstep:=hc.1;omega
      · rw [hcalls];have hstep:=hc.1;omega
      · exact htotal.trans hc.2.2

theorem completed {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets fuel : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (fits : banks.old.count.val+banks.new.count.val≤newCapacity) (enough : banks.old.count.val≤fuel) :
    ∃ changedNew,WordHashLazyAPI.Rep newHash newCapacity changedNew (run oldHash newHash fuel banks).1.new ∧
      view changedNew=unionView old new ∧ (run oldHash newHash fuel banks).1.old.count.val=0 ∧
      (run oldHash newHash fuel banks).2=banks.old.count.val := by
  obtain ⟨changedOld,changedNew,hrep,hview,hcount,hcalls,_⟩:=batch_correct oldCapacity newCapacity oldBuckets newBuckets fuel oldHash newHash old new banks hr fits
  have hz : (run oldHash newHash fuel banks).1.old.count.val=0 := by omega
  have hl:=(WordHashLazyAPI.layout oldCapacity oldHash changedOld _ hrep.1).1
  have hempty : changedOld=[] := List.eq_nil_of_length_eq_zero (by omega)
  have hid : unionView [] changedNew=view changedNew := by
    funext key
    unfold unionView
    cases view changedNew key <;> rfl
  rw [hempty,hid] at hview
  exact ⟨changedNew,hrep.2.1,hview,hz,by rw [hcalls];omega⟩

def retire {width : Nat} (banks : Banks width) : Option (WordHashLazyBank.State width) :=
  if banks.old.count.val=0 then some banks.new else none

theorem retire_correct {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks) (hz : banks.old.count.val=0) :
    retire banks=some banks.new ∧ WordHashLazyAPI.Rep newHash newCapacity new banks.new ∧
      view new=unionView old new := by
  have hl:=(WordHashLazyAPI.layout oldCapacity oldHash old banks.old hr.1).1
  have hempty : old=[] := List.eq_nil_of_length_eq_zero (by omega)
  refine ⟨by simp only [retire,hz,ite_true],hr.2.1,?_⟩
  rw [hempty]
  funext key
  unfold unionView
  cases view new key <;> rfl

theorem initialized_completed {width : Nat} (oldCapacity newCapacity oldBuckets newBuckets fuel : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old : List (Entry width)) (state : WordHashLazyBank.State width)
    (hr : WordHashLazyAPI.Rep oldHash oldCapacity old state)
    (values owners directory data : Array (Word width))
    (hv : values.size=newBuckets) (ho : owners.size=newBuckets) (hdir : directory.size=newBuckets)
    (hd : data.size=4*newCapacity) (hb : newBuckets<2^width)
    (hp : 5*(newCapacity+1)+1<2^width) (fits : state.count.val≤newCapacity)
    (enough : state.count.val≤fuel) :
    ∃ changedNew,
      WordHashLazyAPI.Rep newHash newCapacity changedNew
        (run oldHash newHash fuel (start state values owners directory data)).1.new ∧
      view changedNew=view old ∧
      (run oldHash newHash fuel (start state values owners directory data)).1.old.count.val=0 ∧
      (run oldHash newHash fuel (start state values owners directory data)).2=state.count.val := by
  have hstart:=start_correct oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old state hr
    values owners directory data hv ho hdir hd hb hp
  have hfit : (start state values owners directory data).old.count.val+
      (start state values owners directory data).new.count.val≤newCapacity := by
    simpa only [start,WordHashLazyBank.start,word_value width 0 (Nat.two_pow_pos width),Nat.add_zero] using fits
  obtain ⟨changedNew,hrep,hview,hzero,hcalls⟩:=completed oldCapacity newCapacity oldBuckets newBuckets fuel oldHash newHash old []
    (start state values owners directory data) hstart.1 hfit enough
  rw [hstart.2] at hview
  exact ⟨changedNew,hrep,hview,hzero,hcalls⟩

end DynamicLexBFS.WordHashLazyMigration
