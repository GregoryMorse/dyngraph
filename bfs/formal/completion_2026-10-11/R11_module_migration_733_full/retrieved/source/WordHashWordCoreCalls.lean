module
public import WordHashWordCallContext

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordCoreCalls
open WordHashLookupPacket WordHashWordFields WordHashArenaMode
open WordHashResizeMode (Edit)
open WordHashWordBankCalls WordHashWordMigrationCalls
open WordHashHeapMigration (oldState newState)

theorem charge_append {width : Nat} (left right : List (Call width)) :
    charge (left++right)=charge left+charge right := by
  simp only [charge,List.map_append,List.sum_append]

theorem dual_accounting {width : Nat} (os ns : Bool) (ob oc nb nc : Nat)
    (state : WordHashHeapMigration.State width) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (key value : Word width) :
    let out:=WordHashWordDual.put ob oc nb nc state oh nh key value
    let calls:=dual os ns ob oc nb nc state oh nh key value
    charge calls=out.putWork+out.eraseWork ∧ calls.length≤2 := by
  unfold dual WordHashWordDual.put
  dsimp only [WordHashWordSlotPut.execute,newState]
  split <;> simp_all [charge,work,WordHashWordSlotPut.execute,WordHashWordSlotTrace.erase,oldState]

theorem transfer_accounting {width : Nat} (os ns : Bool) (ob oc nb nc : Nat)
    (state : WordHashHeapMigration.State width) (oh : Word width → Fin oc) (nh : Word width → Fin nc) :
    let out:=WordHashWordTransfer.execute ob oc nb nc state oh nh
    let calls:=transfer os ns ob oc nb nc state oh nh
    charge calls=out.putWork+out.eraseWork ∧ calls.length≤2 := by
  unfold transfer WordHashWordTransfer.execute
  dsimp only
  split
  · change 0=0 ∧ 0≤2
    exact ⟨rfl,by decide⟩
  · exact dual_accounting os ns ob oc nb nc _ oh nh _ _

theorem batch_accounting {width : Nat} (os ns : Bool) (ob oc nb nc : Nat)
    (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (remaining : Word width) (state : WordHashHeapMigration.State width) :
    let out:=WordHashWordMigrationBatch.execute ob oc nb nc oh nh remaining state
    let calls:=batch os ns ob oc nb nc oh nh remaining state
    charge calls=out.putWork+out.eraseWork ∧ calls.length≤2*out.transfers := by
  generalize heq : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    by_cases hz : remaining.val=0
    · rw [batch,dite_eq_left hz,WordHashWordMigrationBatch.execute,dite_eq_left hz]
      change 0=0 ∧ 0≤0
      exact ⟨rfl,Nat.le_refl _⟩
    · rw [batch,dite_eq_right hz,WordHashWordMigrationBatch.execute,dite_eq_right hz]
      by_cases hc : state.oldCount.val=0
      · simp only [hc,ite_true]
        change 0=0 ∧ 0≤0
        exact ⟨rfl,Nat.le_refl _⟩
      · simp only [hc,ite_false]
        have hv:=word_value width (remaining.val-1) (by have h:=remaining.isLt;omega)
        have ht:=ih (remaining.val-1) (by omega) (word width (remaining.val-1))
          (WordHashWordTransfer.execute ob oc nb nc state oh nh).state hv
        have hh:=transfer_accounting os ns ob oc nb nc state oh nh
        dsimp only at ht hh
        rw [charge_append,List.length_append]
        exact ⟨by rw [hh.1,ht.1];omega,by have h:=hh.2;have h':=ht.2;omega⟩

theorem erase_accounting {width : Nat} (os ns : Bool) (ob oc nb nc : Nat)
    (state : WordHashHeapMigration.State width) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (key : Word width) :
    let out:=WordHashWordEraseSchedule.erase ob oc nb nc state oh nh key
    let calls:=WordHashWordScheduleCalls.erase os ns ob oc nb nc state oh nh key
    charge calls=out.putWork+out.eraseWork ∧ calls.length=2 := by
  simp only [WordHashWordScheduleCalls.erase,WordHashWordEraseSchedule.erase,charge,List.map,
    List.sum_cons,List.sum_nil,work,WordHashWordSlotTrace.erase,oldState,newState,List.length_cons,List.length_nil]
  exact ⟨by omega,True.intro⟩

theorem put_accounting {width : Nat} (os ns : Bool) (ob oc nb nc : Nat)
    (state : WordHashHeapMigration.State width) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (key value : Word width) :
    let out:=WordHashWordMigrationBatch.scheduledPut ob oc nb nc state oh nh key value
    let calls:=WordHashWordScheduleCalls.put os ns ob oc nb nc state oh nh key value
    charge calls=out.result.putWork+out.result.eraseWork ∧ calls.length≤2+2*out.result.transfers := by
  have hh:=dual_accounting os ns ob oc nb nc state oh nh key value
  have ht:=batch_accounting os ns ob oc nb nc oh nh (word width 4)
    (WordHashWordDual.put ob oc nb nc state oh nh key value).state
  dsimp only at hh ht
  unfold WordHashWordScheduleCalls.put WordHashWordMigrationBatch.scheduledPut
  dsimp only
  split
  · dsimp only
    rw [charge_append,List.length_append]
    exact ⟨by rw [hh.1,ht.1];omega,by have h:=hh.2;have h':=ht.2;omega⟩
  · dsimp only
    exact ⟨hh.1,by have h:=hh.2;omega⟩

theorem scheduled_erase_accounting {width : Nat} (os ns : Bool) (ob oc nb nc : Nat)
    (state : WordHashHeapMigration.State width) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (key : Word width) :
    let out:=WordHashWordEraseSchedule.scheduledErase ob oc nb nc state oh nh key
    let calls:=WordHashWordScheduleCalls.scheduledErase os ns ob oc nb nc state oh nh key
    charge calls=out.putWork+out.eraseWork ∧ calls.length≤2+2*out.transfers := by
  have hh:=erase_accounting os ns ob oc nb nc state oh nh key
  have ht:=batch_accounting os ns ob oc nb nc oh nh (word width 4)
    (WordHashWordEraseSchedule.erase ob oc nb nc state oh nh key).state
  dsimp only at hh ht
  unfold WordHashWordScheduleCalls.scheduledErase WordHashWordEraseSchedule.scheduledErase
  dsimp only
  rw [charge_append,List.length_append]
  exact ⟨by rw [hh.1,ht.1];omega,by rw [hh.2];have h:=ht.2;omega⟩

def normalizedCalls {width : Nat} (limit : Nat) (current : State width) (edit : Edit width) : List (Call width) :=
  match current.layout,edit with
  | .single cap hash slot,.put key value =>
    [⟨slot,WordHashArena.base limit slot,cap,hash,singleState current,key,.put value⟩]
  | .single cap hash slot,.erase key =>
    [⟨slot,WordHashArena.base limit slot,cap,hash,singleState current,key,.erase⟩]
  | .active oc nc oh nh os ns,.put key value =>
    WordHashWordScheduleCalls.put os ns (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState current) oh nh key value
  | .active oc nc oh nh os ns,.erase key =>
    WordHashWordScheduleCalls.scheduledErase os ns (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState current) oh nh key

def calls {width : Nat} (limit : Nat) (state : State width) (edit : Edit width) : List (Call width) :=
  normalizedCalls limit (WordHashWordArenaCore.normalize state).1 edit

theorem bankwork_accounting {width : Nat} (limit : Nat) (state : State width) (edit : Edit width) :
    let out:=WordHashWordArenaCore.execute limit state edit
    charge (calls limit state edit)=out.bankWork ∧ (calls limit state edit).length≤2+2*out.transfers := by
  unfold WordHashWordArenaCore.execute calls normalizedCalls
  dsimp only
  generalize he : (WordHashWordArenaCore.normalize state).1=current
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | single cap hash slot =>
    cases edit with
    | put key value =>
      simp only []
      split <;> simp only [charge,List.map,List.sum_cons,List.sum_nil,work,
        WordHashWordSlotPut.execute,singleState,List.length_cons,List.length_nil] <;> exact ⟨rfl,by decide⟩
    | erase key =>
      simp only [charge,List.map,List.sum_cons,List.sum_nil,work,WordHashWordSlotTrace.erase,
        singleState,List.length_cons,List.length_nil]
      exact ⟨rfl,by decide⟩
  | active oc nc oh nh os ns =>
    let s : State width:=⟨arena,.active oc nc oh nh os ns,head,count,otherHead,otherCount⟩
    cases edit with
    | put key value => exact put_accounting os ns _ oc _ nc (dualState s) oh nh key value
    | erase key => exact scheduled_erase_accounting os ns _ oc _ nc (dualState s) oh nh key

theorem work_count {width : Nat} (limit : Nat) (state : State width) (edit : Edit width)
    (contents : Nat → Option Nat) (ho : Owned limit state)
    (hv : WordHashResizeMode.Valid (view limit state) contents) :
    let out:=WordHashWordArenaCore.execute limit state edit
    out.work≤320+432*out.transfers+charge (calls limit state edit) ∧
      (calls limit state edit).length≤2+2*out.transfers := by
  have hr:=WordHashWordArenaCore.refinement limit state edit ho contents hv
  have hc:=bankwork_accounting limit state edit
  dsimp only at hr hc ⊢
  rw [hc.1]
  exact ⟨hr.2.1,hc.2⟩

open WordHashWordCallContext

set_option maxHeartbeats 800000 in
theorem normalized_contexts {width : Nat} (limit : Nat) (left right : State width) (edit : Edit width)
    (cl cr : Nat → Option Nat) (hol : Owned limit left) (hor : Owned limit right)
    (hvl : WordHashResizeMode.Valid (view limit left) cl) (hvr : WordHashResizeMode.Valid (view limit right) cr)
    (hc : WordHashArenaSlots.Aligned limit left right) (hn : WordHashResizeMode.Normal (view limit left)) :
    Corresponding (normalizedCalls limit left edit) (normalizedCalls limit right edit) := by
  have ha:=hc
  have hl:=hol
  have hr:=hor
  have lv:=hvl
  have rv:=hvr
  have normal:=hn
  unfold normalizedCalls
  rcases left with ⟨la,llayout,lhead,lcount,loh,loc⟩
  rcases right with ⟨ra,rlayout,rhead,rcount,roh,roc⟩
  have hshape:=ha.2.2
  cases llayout with
  | single cap lhash slot =>
    cases rlayout with
    | active oc nc oh nh os ns => cases hshape
    | single rcap rhash rslot =>
      change cap=rcap ∧ slot=rslot ∧ _ at hshape
      obtain ⟨he,hs,hbank⟩:=hshape
      subst rcap;subst rslot
      let l : State width:=⟨la,.single cap lhash slot,lhead,lcount,loh,loc⟩
      let r : State width:=⟨ra,.single cap rhash slot,rhead,rcount,roh,roc⟩
      change ∃ c records,WordHashLazyAPI.Rep lhash c records (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState l)) ∧ _ at lv
      change ∃ c records,WordHashLazyAPI.Rep rhash c records (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState r)) ∧ _ at rv
      obtain ⟨lcap,lrecords,lrep,_⟩:=lv
      obtain ⟨rcap,rrecords,rrep,_⟩:=rv
      have he:=WordHashWordArenaCore.capacity_eq (WordHashArena.base limit slot) cap lcap (singleState l) lhash lrecords lrep
      have hf:=WordHashWordArenaCore.capacity_eq (WordHashArena.base limit slot) cap rcap (singleState r) rhash rrecords rrep
      subst lcap;subst rcap
      cases edit with
      | put key value =>
        exact .cons (represented_pair slot (WordHashArena.base limit slot) cap lhash rhash
          (singleState l) (singleState r) lrecords rrecords key (.put value) lrep rrep hbank) .nil
      | erase key =>
        exact .cons (represented_pair slot (WordHashArena.base limit slot) cap lhash rhash
          (singleState l) (singleState r) lrecords rrecords key .erase lrep rrep hbank) .nil
  | active oc nc lo lnHash os ns =>
    cases rlayout with
    | single cap hash slot => cases hshape
    | active roc rnc ro rn ros rns =>
      change oc=roc ∧ nc=rnc ∧ os=ros ∧ ns=rns ∧ _ at hshape
      obtain ⟨he,hf,hg,hh,hpair⟩:=hshape
      subst roc;subst rnc;subst ros;subst rns
      let l : State width:=⟨la,.active oc nc lo lnHash os ns,lhead,lcount,loh,loc⟩
      let r : State width:=⟨ra,.active oc nc ro rn os ns,rhead,rcount,roh,roc⟩
      change ∃ lc nc ol nl,WordHashLazyMigration.Rep lo lnHash lc nc ol nl
        (WordHashHeapMigration.view (WordHashArena.base limit os) oc (WordHashArena.base limit ns) _ (dualState l)) ∧ _ at lv
      change ∃ lc nc ol nl,WordHashLazyMigration.Rep ro rn lc nc ol nl
        (WordHashHeapMigration.view (WordHashArena.base limit os) oc (WordHashArena.base limit ns) _ (dualState r)) ∧ _ at rv
      obtain ⟨olc,nlc,ol,nl,lrep,_,slack⟩:=lv
      obtain ⟨orc,nrc,orr,nr,rrep,_,_⟩:=rv
      have he:=WordHashWordArenaCore.capacity_eq (WordHashArena.base limit os) oc olc (WordHashHeapMigration.oldState (dualState l)) lo ol lrep.1
      have hf:=WordHashWordArenaCore.capacity_eq (WordHashArena.base limit ns) nc nlc (WordHashHeapMigration.newState (dualState l)) lnHash nl lrep.2.1
      have hg:=WordHashWordArenaCore.capacity_eq (WordHashArena.base limit os) oc orc (WordHashHeapMigration.oldState (dualState r)) ro orr rrep.1
      have hh:=WordHashWordArenaCore.capacity_eq (WordHashArena.base limit ns) nc nrc (WordHashHeapMigration.newState (dualState r)) rn nr rrep.2.1
      subst olc;subst nlc;subst orc;subst nrc
      have claim:=hl.2.2
      change 0<oc ∧ 0<nc ∧ os≠ns ∧ (WordHashArena.get la os).val=oc ∧ (WordHashArena.get la ns).val=nc at claim
      have hob : oc≤limit :=by have h:=claimed_bound limit la os hl.1;rw [claim.2.2.2.1] at h;exact h
      have hnb : nc≤limit :=by have h:=claimed_bound limit la ns hl.1;rw [claim.2.2.2.2] at h;exact h
      have how:=WordHashWordArenaCore.strict_end limit oc os hob hl.2.1
      have hnw:=WordHashWordArenaCore.strict_end limit nc ns hnb hl.2.1
      have hsep:=lane_separation limit oc nc os ns hob hnb claim.2.2.1
      cases edit with
      | put key value =>
        have hlen:=(WordHashLazyAPI.layout nc lnHash nl _ lrep.2.1).1
        change loc.val=nl.length at hlen
        change 0<lcount.val at normal
        change 4*(lcount.val+loc.val)+lcount.val≤4*nc at slack
        have room : nl.length<nc :=by omega
        exact put_contexts os ns (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc
          lo ro lnHash rn ol nl orr nr (dualState l) (dualState r) key value lrep rrep hpair room how hnw hsep
      | erase key =>
        exact scheduled_erase_contexts os ns (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc
          lo ro lnHash rn ol nl orr nr (dualState l) (dualState r) key lrep rrep hpair how hnw hsep

theorem contexts {width : Nat} (limit : Nat) (left right : State width) (edit : Edit width)
    (cl cr : Nat → Option Nat) (hol : Owned limit left) (hor : Owned limit right)
    (hvl : WordHashResizeMode.Valid (view limit left) cl) (hvr : WordHashResizeMode.Valid (view limit right) cr)
    (hc : WordHashArenaSlots.Aligned limit left right) :
    Corresponding (calls limit left edit) (calls limit right edit) := by
  have hl:=normalize_owned limit left hol
  have hr:=normalize_owned limit right hor
  have lv:=WordHashResizeMode.normalize_valid (view limit left) cl hvl
  have rv:=WordHashResizeMode.normalize_valid (view limit right) cr hvr
  have hn:=WordHashResizeMode.normalize_normal (view limit left)
  rw [←normalize_view] at lv hn
  rw [←normalize_view] at rv
  have hc':=WordHashArenaSlots.normalize_aligned limit left right hc
  unfold calls
  rw [(WordHashWordArenaCore.normalize_refinement left).1,(WordHashWordArenaCore.normalize_refinement right).1]
  exact normalized_contexts limit (normalize left) (normalize right) edit cl cr hl hr lv rv hc' hn

end DynamicLexBFS.WordHashWordCoreCalls
