module
public import WordHashResizeMode

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashResizeController
open WordHashLookupPacket WordHashResizeMode
open WordHashLazySchedule (target)

structure Supply (width : Nat) where
  buckets : Nat
  hash : Word width → Fin buckets
  values : Array (Word width)
  owners : Array (Word width)
  directory : Array (Word width)
  data : Array (Word width)

def Editable {width : Nat} : Mode width → Prop
  | .single _ _ state => state.count.val<state.data.size/4
  | .active _ _ _ _ banks => 0<banks.old.count.val

theorem editable_normalize {width : Nat} (mode : Mode width) (he : Editable mode) : normalize mode=mode := by
  cases mode with
  | single buckets hash state => rfl
  | active oldBuckets newBuckets oldHash newHash banks =>
    have hz : banks.old.count.val≠0 := by change 0<banks.old.count.val at he;omega
    simp only [normalize,hz,ite_false]

theorem core_success {width : Nat} (mode : Mode width) (contents : Nat → Option Nat)
    (hv : Valid mode contents) (he : Editable mode) (edit : Edit width) : (applyCore mode edit).1=true := by
  have hn:=editable_normalize mode he
  cases mode with
  | single buckets hash state =>
    obtain ⟨capacity,records,hr,_⟩:=hv
    cases edit with
    | put key value =>
      have hl:=WordHashLazyAPI.layout capacity hash records state hr
      have hroom : records.length<capacity := by change state.count.val<state.data.size/4 at he;rw [hl.1,hl.2.2] at he;exact he
      obtain ⟨changed,hput,_,_⟩:=WordHashLazyAPI.put_correct capacity hash records state hr key value (Or.inr hroom)
      simp only [applyCore,hn,hput]
    | erase key => rfl
  | active oldBuckets newBuckets oldHash newHash banks =>
    obtain ⟨oldCapacity,newCapacity,old,new,hr,_,slack⟩:=hv
    cases edit with
    | put key value =>
      have hl:=WordHashLazyAPI.layout newCapacity newHash new banks.new hr.2.1
      have hroom : new.length<newCapacity := by change 0<banks.old.count.val at he;rw [←hl.1];omega
      obtain ⟨_,_,_,reply,_,_,_⟩:=WordHashLazySchedule.put_admitted oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key value hroom
      simp only [applyCore,hn,WordHashLazySchedule.scheduledPut,reply,ite_true]
    | erase key => simp only [applyCore,hn]

theorem selected_positive (count capacity destination : Nat) (hs : target count capacity=some destination) : 0<destination := by
  by_cases hf : count=capacity
  · simp only [target,WordHashMigrationBatch.target,hf,ite_true] at hs
    have he : destination=max 4 (2*capacity) := (Option.some.inj hs).symm
    have hb : 4≤destination := by rw [he];exact Nat.le_max_left _ _
    omega
  · by_cases hl : 8≤capacity ∧ 4*count≤capacity
    · simp only [target,WordHashMigrationBatch.target,hf,hl,ite_false] at hs
      have he : destination=capacity/2 := (Option.some.inj hs).symm
      omega
    · simp only [target,WordHashMigrationBatch.target,hf,hl,ite_false] at hs;cases hs

def prepare {width : Nat} (mode : Mode width) (supply : Option (Supply width)) : Option (Mode width) :=
  match normalize mode with
  | .active oldBuckets newBuckets oldHash newHash banks => some (.active oldBuckets newBuckets oldHash newHash banks)
  | .single buckets hash state =>
    match target state.count.val (state.data.size/4) with
    | none => some (.single buckets hash state)
    | some capacity =>
      match supply with
      | none => none
      | some raw =>
        if raw.buckets=capacity then
          match WordHashLazySchedule.begin state raw.values raw.owners raw.directory raw.data with
          | none => none
          | some banks => some (normalize (.active buckets raw.buckets hash raw.hash banks))
        else none

theorem prepare_sound {width : Nat} (mode : Mode width) (contents : Nat → Option Nat)
    (hv : Valid mode contents) (supply : Option (Supply width)) (next : Mode width)
    (hs : prepare mode supply=some next) : Valid next contents ∧ Editable next := by
  have hvalid:=normalize_valid mode contents hv
  have hnormal:=normalize_normal mode
  cases hn : normalize mode with
  | active oldBuckets newBuckets oldHash newHash banks =>
    rw [hn] at hvalid hnormal
    simp only [prepare,hn] at hs
    have he:=Option.some.inj hs;subst next
    exact ⟨hvalid,hnormal⟩
  | single buckets hash state =>
    rw [hn] at hvalid
    obtain ⟨oldCapacity,old,hr,hmap⟩:=hvalid
    have hl:=WordHashLazyAPI.layout oldCapacity hash old state hr
    cases ht : target state.count.val (state.data.size/4) with
    | none =>
      simp only [prepare,hn,ht] at hs
      have he:=Option.some.inj hs;subst next
      refine ⟨⟨oldCapacity,old,hr,hmap⟩,?_⟩
      have hne : state.count.val≠state.data.size/4 := by
        intro he
        simp only [target,WordHashMigrationBatch.target,he,ite_true] at ht;cases ht
      have hb : state.count.val≤state.data.size/4 := by rw [hl.2.2];exact hr.model.count_le
      change state.count.val<state.data.size/4
      omega
    | some capacity =>
      cases supply with
      | none => simp only [prepare,hn,ht] at hs;cases hs
      | some raw =>
        rcases raw with ⟨newBuckets,newHash,values,owners,directory,data⟩
        by_cases hb : newBuckets=capacity
        · subst capacity
          cases hbegin : WordHashLazySchedule.begin state values owners directory data with
          | none => simp only [prepare,hn,ht,hbegin,ite_true] at hs;cases hs
          | some banks =>
            have hguard:=hbegin
            unfold WordHashLazySchedule.begin at hguard
            rw [ht] at hguard
            simp only [] at hguard
            by_cases hfit : values.size=newBuckets ∧ owners.size=newBuckets ∧ directory.size=newBuckets ∧
                data.size=4*newBuckets ∧ 5*(newBuckets+1)+1<2^width
            · rw [ite_eq_left hfit] at hguard
              have heq:=Option.some.inj hguard;subst banks
              rcases hfit with ⟨hvalues,howners,hdirectory,hdata,hwords⟩
              have selected : target state.count.val oldCapacity=some newBuckets := by rw [←hl.2.2];exact ht
              have entry:=WordHashLazySchedule.begin_correct oldCapacity newBuckets buckets hash newHash old state hr
                values owners directory data hvalues howners hdirectory hdata hwords selected
              have hactive : Valid (.active buckets newBuckets hash newHash
                  (WordHashLazyMigration.start state values owners directory data)) contents := by
                exact ⟨oldCapacity,newBuckets,old,[],entry.2.1,hmap,entry.2.2⟩
              simp only [prepare,hn,ht,hbegin,ite_true] at hs
              have he:=Option.some.inj hs;subst next
              refine ⟨normalize_valid _ _ hactive,?_⟩
              by_cases hz : state.count.val=0
              · have hp:=selected_positive state.count.val (state.data.size/4) newBuckets ht
                simp only [normalize,WordHashLazyMigration.start,hz,ite_true,Editable,WordHashLazyBank.start,
                  word_value width 0 (Nat.two_pow_pos width),hdata,Nat.mul_div_cancel_left _ (by decide : 0<4)]
                exact hp
              · simp only [normalize,WordHashLazyMigration.start,hz,ite_false,Editable];omega
            · rw [ite_eq_right hfit] at hguard;cases hguard
        · simp only [prepare,hn,ht,hb,ite_false] at hs;cases hs

def step {width : Nat} (mode : Mode width) (edit : Edit width) (supply : Option (Supply width)) : Bool × Mode width × Nat :=
  match prepare mode supply with
  | none => (false,mode,0)
  | some next => applyCore next edit

theorem step_correct {width : Nat} (mode : Mode width) (contents : Nat → Option Nat)
    (hv : Valid mode contents) (edit : Edit width) (supply : Option (Supply width)) :
    Valid (step mode edit supply).2.1 (if (step mode edit supply).1 then effect contents edit else contents) ∧
      (step mode edit supply).2.2≤4 := by
  cases hp : prepare mode supply with
  | none => simp only [step,hp];exact ⟨hv,by omega⟩
  | some next =>
    have hn:=prepare_sound mode contents hv supply next hp
    simp only [step,hp]
    exact core_correct next contents hn.1 edit

theorem step_success {width : Nat} (mode : Mode width) (contents : Nat → Option Nat)
    (hv : Valid mode contents) (edit : Edit width) (supply : Option (Supply width)) (next : Mode width)
    (hp : prepare mode supply=some next) : (step mode edit supply).1=true := by
  have hn:=prepare_sound mode contents hv supply next hp
  simp only [step,hp]
  exact core_success next contents hn.1 hn.2 edit

theorem step_rejected {width : Nat} (mode : Mode width) (edit : Edit width) (supply : Option (Supply width))
    (hp : prepare mode supply=none) : step mode edit supply=(false,mode,0) := by simp only [step,hp]

def drive {width : Nat} (mode : Mode width) : List (Edit width × Option (Supply width)) → Mode width × List (Bool × Nat)
  | [] => (mode,[])
  | (edit,supply)::rest =>
    let changed:=step mode edit supply
    let reply:=(changed.1,changed.2.2)
    let tail:=drive changed.2.1 rest
    (tail.1,reply::tail.2)

def replay {width : Nat} (contents : Nat → Option Nat) :
    List (Edit width × Option (Supply width)) → List (Bool × Nat) → Nat → Option Nat
  | (edit,_)::rest,(success,_)::replies => replay (if success then effect contents edit else contents) rest replies
  | _,_ => contents

theorem history {width : Nat} (mode : Mode width) (contents : Nat → Option Nat)
    (hv : Valid mode contents) (edits : List (Edit width × Option (Supply width))) :
    Valid (drive mode edits).1 (replay contents edits (drive mode edits).2) ∧
      (drive mode edits).2.length=edits.length ∧ ∀ reply∈(drive mode edits).2,reply.2≤4 := by
  induction edits generalizing mode contents with
  | nil => exact ⟨hv,rfl,by intro reply hr;cases hr⟩
  | cons input rest ih =>
    obtain ⟨edit,supply⟩:=input
    have hs:=step_correct mode contents hv edit supply
    have ht:=ih (step mode edit supply).2.1 _ hs.1
    refine ⟨ht.1,?_,?_⟩
    · change (drive (step mode edit supply).2.1 rest).2.length+1=rest.length+1
      rw [ht.2.1]
    · intro reply hr
      rcases List.mem_cons.mp hr with he | hm
      · subst reply;exact hs.2
      · exact ht.2.2 reply hm

end DynamicLexBFS.WordHashResizeController
