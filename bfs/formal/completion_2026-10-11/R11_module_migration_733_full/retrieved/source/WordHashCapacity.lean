module
public import WordHashLiveCounts

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashCapacity
open WordHashLookupPacket WordHashResizeMode WordHashResizeController
open WordHashLazySchedule (target)

def capacity {width : Nat} (state : WordHashLazyBank.State width) : Nat := state.data.size/4

def live {width : Nat} : Mode width → Nat
  | .single _ _ state => state.count.val
  | .active _ _ _ _ banks => banks.old.count.val+banks.new.count.val

def Budget {width : Nat} : Mode width → Prop
  | .single buckets _ state => buckets=capacity state ∧ capacity state≤4*(state.count.val+2)
  | .active oldBuckets newBuckets _ _ banks =>
      oldBuckets=capacity banks.old ∧ newBuckets=capacity banks.new ∧
      capacity banks.old≤2*capacity banks.new+1 ∧
      3*capacity banks.new+2*banks.old.count.val≤8*(banks.old.count.val+banks.new.count.val+2)

def Prepared {width : Nat} : Mode width → Prop
  | .single _ _ state => capacity state≤4*(state.count.val-1+2)
  | .active _ _ _ _ _ => True

theorem normalize_budget {width : Nat} (mode : Mode width) (hb : Budget mode) : Budget (normalize mode) := by
  cases mode with
  | single buckets hash state => exact hb
  | active oldBuckets newBuckets oldHash newHash banks =>
    change _ ∧ _ ∧ _ ∧ _ at hb
    by_cases hz : banks.old.count.val=0
    · simp only [normalize,hz,ite_true,Budget]
      exact ⟨hb.2.1,by omega⟩
    · simp only [normalize,hz,ite_false];exact hb

theorem normalize_prepared {width : Nat} (mode : Mode width) (hb : Budget mode)
    (hp : Prepared mode) : Prepared (normalize mode) := by
  cases mode with
  | single buckets hash state => exact hp
  | active oldBuckets newBuckets oldHash newHash banks =>
    change _ ∧ _ ∧ _ ∧ _ at hb
    by_cases hz : banks.old.count.val=0
    · simp only [normalize,hz,ite_true,Prepared]
      omega
    · simp only [normalize,hz,ite_false,Prepared]

theorem unselected_margin (count cap : Nat) (ht : target count cap=none) : cap≤4*(count-1+2) := by
  by_cases hf : count=cap
  · simp only [target,WordHashMigrationBatch.target,hf,ite_true] at ht;cases ht
  · by_cases hs : 8≤cap ∧ 4*count≤cap
    · simp only [target,WordHashMigrationBatch.target,hf,hs,ite_false] at ht;cases ht
    · omega

theorem selected_density (count cap destination : Nat) (hb : cap≤4*(count+2))
    (ht : target count cap=some destination) :
    cap≤2*destination+1 ∧ 3*destination+2*count≤8*(count+2) := by
  by_cases hf : count=cap
  · simp only [target,WordHashMigrationBatch.target,hf,ite_true] at ht
    have he : destination=max 4 (2*cap) := (Option.some.inj ht).symm
    omega
  · by_cases hs : 8≤cap ∧ 4*count≤cap
    · simp only [target,WordHashMigrationBatch.target,hf,hs,ite_false] at ht
      have he : destination=cap/2 := (Option.some.inj ht).symm
      omega
    · simp only [target,WordHashMigrationBatch.target,hf,hs,ite_false] at ht;cases ht

theorem prepare_budget {width : Nat} (mode : Mode width) (hb : Budget mode)
    (supply : Option (Supply width)) (next : Mode width) (hs : prepare mode supply=some next) :
    Budget next ∧ Prepared next := by
  have hbudget:=normalize_budget mode hb
  cases hn : normalize mode with
  | active oldBuckets newBuckets oldHash newHash banks =>
    rw [hn] at hbudget
    simp only [prepare,hn] at hs
    have he:=Option.some.inj hs;subst next
    exact ⟨hbudget,True.intro⟩
  | single buckets hash state =>
    rw [hn] at hbudget
    change buckets=capacity state ∧ capacity state≤4*(state.count.val+2) at hbudget
    cases ht : target state.count.val (state.data.size/4) with
    | none =>
      simp only [prepare,hn,ht] at hs
      have he:=Option.some.inj hs;subst next
      exact ⟨hbudget,unselected_margin _ _ ht⟩
    | some cap =>
      cases supply with
      | none => simp only [prepare,hn,ht] at hs;cases hs
      | some raw =>
        rcases raw with ⟨newBuckets,newHash,values,owners,directory,data⟩
        by_cases hbuckets : newBuckets=cap
        · subst cap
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
              have hd:=selected_density state.count.val (capacity state) newBuckets hbudget.2 ht
              have hentry : Budget (.active buckets newBuckets hash newHash
                  (WordHashLazyMigration.start state values owners directory data)) := by
                simp only [Budget,WordHashLazyMigration.start,capacity,WordHashLazyBank.start,
                  hfit.2.2.2.1,Nat.mul_div_cancel_left _ (by decide : 0<4),
                  word_value width 0 (Nat.two_pow_pos width),Nat.add_zero]
                exact ⟨hbudget.1,True.intro,hd⟩
              simp only [prepare,hn,ht,hbegin,ite_true] at hs
              have he:=Option.some.inj hs;subst next
              exact ⟨normalize_budget _ hentry,normalize_prepared _ hentry True.intro⟩
            · rw [ite_eq_right hfit] at hguard;cases hguard
        · simp only [prepare,hn,ht,hbuckets,ite_false] at hs;cases hs

theorem active_progress (oldLive newLive oldSource newSource destination : Nat)
    (hd : 3*destination+2*oldSource≤8*(oldLive+2))
    (hl : oldLive≤newLive+1) (hp : 0<newSource → newSource+4≤oldSource) :
    if newSource=0 then destination≤4*(newLive+2)
    else 3*destination+2*newSource≤8*(newLive+2) := by
  by_cases hz : newSource=0
  · rw [ite_eq_left hz];omega
  · rw [ite_eq_right hz]
    have hs:=hp (by omega)
    omega

theorem rep_capacity {width buckets : Nat} (cap : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashLazyBank.State width)
    (hr : WordHashLazyAPI.Rep hash cap records state) : capacity state=cap :=
  (WordHashLazyAPI.layout cap hash records state hr).2.2

theorem active_next_budget {width oldBuckets newBuckets : Nat}
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (banks next : WordHashLazyMigration.Banks width)
    (hb : Budget (.active oldBuckets newBuckets oldHash newHash banks))
    (ho : capacity next.old=capacity banks.old) (hn : capacity next.new=capacity banks.new)
    (hl : banks.old.count.val+banks.new.count.val≤next.old.count.val+next.new.count.val+1)
    (hp : 0<next.old.count.val → next.old.count.val+4≤banks.old.count.val) :
    Budget (normalize (.active oldBuckets newBuckets oldHash newHash next)) := by
  change _ ∧ _ ∧ _ ∧ _ at hb
  have hd:=active_progress _ _ _ _ _ hb.2.2.2 hl hp
  by_cases hz : next.old.count.val=0
  · simp only [normalize,hz,ite_true,Budget]
    rw [hn]
    rw [ite_eq_left hz] at hd
    exact ⟨hb.2.1,by omega⟩
  · simp only [normalize,hz,ite_false,Budget]
    rw [ho,hn]
    rw [ite_eq_right hz] at hd
    exact ⟨hb.1,hb.2.1,hb.2.2.1,hd⟩

theorem core_budget {width : Nat} (mode : Mode width) (contents : Nat → Option Nat)
    (hv : Valid mode contents) (hb : Budget mode) (hp : Prepared mode) (edit : Edit width) :
    Budget (applyCore mode edit).2.1 := by
  have hvalid:=normalize_valid mode contents hv
  have hbudget:=normalize_budget mode hb
  have hprepared:=normalize_prepared mode hb hp
  have hnormal:=normalize_normal mode
  cases he : normalize mode with
  | single buckets hash state =>
    rw [he] at hvalid hbudget hprepared
    obtain ⟨cap,records,hr,_⟩:=hvalid
    have hc:=rep_capacity cap hash records state hr
    change buckets=capacity state ∧ capacity state≤4*(state.count.val+2) at hbudget
    change capacity state≤4*(state.count.val-1+2) at hprepared
    cases edit with
    | put key value =>
      cases hput : WordHashLazyAPI.put state hash key value with
      | none => simp only [applyCore,he,hput];exact hbudget
      | some changed =>
        have hout:=WordHashLazyAPI.put_output cap hash records state changed hr key value hput
        have hcc:=rep_capacity cap hash _ changed hout.1
        have hd:=WordHashLiveCounts.put_delta cap hash records state changed hr key value hput
        have hle : state.count.val≤changed.count.val := by
          by_cases hm : WordHashBoundedMap.view records key.val=none <;>
            simp only [hm,ite_true,ite_false] at hd <;> omega
        simp only [applyCore,he,hput,Budget]
        exact ⟨hbudget.1.trans (hc.trans hcc.symm),by omega⟩
    | erase key =>
      obtain ⟨changed,hrep,_⟩:=WordHashLazyAPI.erase_correct cap hash records state hr key
      have hcc:=rep_capacity cap hash changed _ hrep
      have hd:=WordHashLiveCounts.erase_bounds cap hash records state hr key
      simp only [applyCore,he,Budget]
      exact ⟨hbudget.1.trans (hc.trans hcc.symm),by omega⟩
  | active oldBuckets newBuckets oldHash newHash banks =>
    rw [he] at hvalid hbudget hnormal
    obtain ⟨oldCapacity,newCapacity,old,new,hr,_,slack⟩:=hvalid
    have hco:=rep_capacity oldCapacity oldHash old banks.old hr.1
    have hcn:=rep_capacity newCapacity newHash new banks.new hr.2.1
    cases edit with
    | put key value =>
      obtain ⟨changedOld,changedNew,hrep,_,_,_⟩:=WordHashLazySchedule.scheduled_put
        oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key value hnormal slack
      have hcount:=WordHashLiveCounts.scheduled_put_laws oldCapacity newCapacity oldBuckets newBuckets
        oldHash newHash old new banks hr key value hnormal slack
      have ho:=(rep_capacity oldCapacity oldHash changedOld _ hrep.1).trans hco.symm
      have hn:=(rep_capacity newCapacity newHash changedNew _ hrep.2.1).trans hcn.symm
      have hbound:=active_next_budget oldHash newHash banks _ hbudget ho hn (by have h:=hcount.1;omega) hcount.2.2
      simp only [applyCore,he]
      exact hbound
    | erase key =>
      obtain ⟨changedOld,changedNew,hrep,_,_,_⟩:=WordHashLazySchedule.scheduled_erase
        oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr key slack
      have hcount:=WordHashLiveCounts.scheduled_erase_laws oldCapacity newCapacity oldBuckets newBuckets
        oldHash newHash old new banks hr key slack
      have ho:=(rep_capacity oldCapacity oldHash changedOld _ hrep.1).trans hco.symm
      have hn:=(rep_capacity newCapacity newHash changedNew _ hrep.2.1).trans hcn.symm
      have hbound:=active_next_budget oldHash newHash banks _ hbudget ho hn hcount.2.1 hcount.2.2
      simp only [applyCore,he]
      exact hbound

theorem step_budget {width : Nat} (mode : Mode width) (contents : Nat → Option Nat)
    (hv : Valid mode contents) (hb : Budget mode) (edit : Edit width) (supply : Option (Supply width)) :
    Budget (step mode edit supply).2.1 := by
  cases hs : prepare mode supply with
  | none => simp only [WordHashResizeController.step,hs];exact hb
  | some next =>
    have hn:=prepare_sound mode contents hv supply next hs
    have hp:=prepare_budget mode hb supply next hs
    simp only [WordHashResizeController.step,hs]
    exact core_budget next contents hn.1 hp.1 hp.2 edit

theorem history_budget {width : Nat} (mode : Mode width) (contents : Nat → Option Nat)
    (hv : Valid mode contents) (hb : Budget mode) (edits : List (Edit width × Option (Supply width))) :
    Budget (drive mode edits).1 := by
  induction edits generalizing mode contents with
  | nil => exact hb
  | cons input rest ih =>
    obtain ⟨edit,supply⟩:=input
    have hs:=step_correct mode contents hv edit supply
    have hbnext:=step_budget mode contents hv hb edit supply
    exact ih (step mode edit supply).2.1 _ hs.1 hbnext

end DynamicLexBFS.WordHashCapacity
