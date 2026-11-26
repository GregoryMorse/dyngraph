import WordHashWordScheduleSites

set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordCoreSites
open WordHashLookupPacket WordHashWordFields WordHashArenaMode
open WordHashResizeMode (Edit)

def normalizedEvents {width : Nat} (limit : Nat) (current : State width) (edit : Edit width) : List (WordHashWordEraseSites.Event width) :=
  match current.layout,edit with
  | .single cap hash slot,.put key value =>
    let placed:=WordHashWordPut.execute (environment width (WordHashArena.base limit slot) cap current.head current.count) value
      (WordHashWordErase.entry (singleState current) (word width (hash key).val) current.count key (word width 0))
    [⟨⟨.put,key⟩,placed.work⟩]
  | .single cap hash slot,.erase key =>
    WordHashWordEraseSites.events (WordHashArena.base limit slot) cap current.head current.count hash
      (WordHashWordErase.entry (singleState current) (word width (hash key).val) current.count key (word width 0))
  | .active oc nc oh nh os ns,.put key value =>
    WordHashWordScheduleSites.putEvents (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState current) oh nh key value
  | .active oc nc oh nh os ns,.erase key =>
    WordHashWordScheduleSites.scheduledEraseEvents (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState current) oh nh key

def events {width : Nat} (limit : Nat) (state : State width) (edit : Edit width) : List (WordHashWordEraseSites.Event width) :=
  normalizedEvents limit (WordHashWordArenaCore.normalize state).1 edit

theorem work_length {width : Nat} (limit : Nat) (state : State width) (edit : Edit width) (hw : 7<2^width) :
    let out:=WordHashWordArenaCore.execute limit state edit
    out.work≤1024+560*out.transfers+WordHashWordEraseSites.charge (events limit state edit) ∧
      (events limit state edit).length≤8+5*out.transfers := by
  have hn:=(WordHashWordArenaCore.normalize_refinement state).2
  dsimp only
  unfold WordHashWordArenaCore.execute events normalizedEvents
  dsimp only
  generalize he : (WordHashWordArenaCore.normalize state).1=current
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | single cap hash slot =>
    let s : State width:=⟨arena,.single cap hash slot,head,count,otherHead,otherCount⟩
    cases edit with
    | put key value =>
      simp only []
      split <;> simp only [WordHashWordEraseSites.charge,List.map,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
        <;> exact ⟨by omega,by decide⟩
    | erase key =>
      have h:=WordHashWordEraseSites.work_covered (WordHashArena.base limit slot) cap head count hash
        (WordHashWordErase.entry (singleState s) (word width (hash key).val) count key (word width 0)) hw
      have hl:=WordHashWordEraseSites.events_length (WordHashArena.base limit slot) cap head count hash
        (WordHashWordErase.entry (singleState s) (word width (hash key).val) count key (word width 0))
      dsimp only [s] at h hl
      simp only []
      exact ⟨by omega,by omega⟩
  | active oc nc oh nh os ns =>
    let s : State width:=⟨arena,.active oc nc oh nh os ns,head,count,otherHead,otherCount⟩
    cases edit with
    | put key value =>
      have h:=WordHashWordScheduleSites.put_work_length (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState s) oh nh key value hw
      have hr:=(WordHashWordArenaCore.normalize_refinement (dualResult s
        (WordHashWordMigrationBatch.scheduledPut (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState s) oh nh key value).result.state)).2
      dsimp only [s] at h hr
      simp only []
      exact ⟨by have h':=h.1;omega,by have h':=h.2;omega⟩
    | erase key =>
      have h:=WordHashWordScheduleSites.scheduled_erase_work_length (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState s) oh nh key hw
      have hr:=(WordHashWordArenaCore.normalize_refinement (dualResult s
        (WordHashWordEraseSchedule.scheduledErase (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState s) oh nh key).state)).2
      dsimp only [s] at h hr
      simp only []
      exact ⟨by have h':=h.1;omega,by have h':=h.2;omega⟩

set_option maxHeartbeats 800000 in
theorem normalized_events_coupled {width : Nat} (limit : Nat) (left right : State width) (edit : Edit width)
    (cl cr : Nat → Option Nat) (hol : Owned limit left) (hor : Owned limit right)
    (hvl : WordHashResizeMode.Valid (view limit left) cl) (hvr : WordHashResizeMode.Valid (view limit right) cr)
    (hc : WordHashArenaSlots.Aligned limit left right) (hn : WordHashResizeMode.Normal (view limit left)) :
    (normalizedEvents limit left edit).map WordHashWordEraseSites.Event.site=
      (normalizedEvents limit right edit).map WordHashWordEraseSites.Event.site := by
  have ha:=hc
  have hl:=hol
  have hr:=hor
  have lv:=hvl
  have rv:=hvr
  have ln:=hn
  unfold normalizedEvents
  dsimp only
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
      have claim:=hl.2.2
      change 0<cap ∧ (WordHashArena.get la slot).val=cap ∧ _ at claim
      have hb : cap≤limit :=by have h:=claimed_bound limit la slot hl.1;rw [claim.2.1] at h;exact h
      have hw:=WordHashWordArenaCore.strict_end limit cap slot hb hl.2.1
      cases edit with
      | put key value => rfl
      | erase key =>
        exact WordHashWordEraseSites.events_coupled (WordHashArena.base limit slot) (WordHashArena.base limit slot) cap
          (singleState l) (singleState r) lhash rhash lrecords rrecords key lrep rrep hbank hw hw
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
        change 0<lcount.val at ln
        change 4*(lcount.val+loc.val)+lcount.val≤4*nc at slack
        have room : nl.length<nc :=by omega
        exact WordHashWordScheduleSites.put_events_coupled (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc
          lo ro lnHash rn ol nl orr nr (dualState l) (dualState r) key value lrep rrep hpair room how hnw hsep
      | erase key =>
        exact WordHashWordScheduleSites.scheduled_erase_events_coupled (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc
          lo ro lnHash rn ol nl orr nr (dualState l) (dualState r) key lrep rrep hpair how hnw hsep

theorem events_coupled {width : Nat} (limit : Nat) (left right : State width) (edit : Edit width)
    (cl cr : Nat → Option Nat) (hol : Owned limit left) (hor : Owned limit right)
    (hvl : WordHashResizeMode.Valid (view limit left) cl) (hvr : WordHashResizeMode.Valid (view limit right) cr)
    (hc : WordHashArenaSlots.Aligned limit left right) :
    (events limit left edit).map WordHashWordEraseSites.Event.site=
      (events limit right edit).map WordHashWordEraseSites.Event.site := by
  have hl:=normalize_owned limit left hol
  have hr:=normalize_owned limit right hor
  have lv:=WordHashResizeMode.normalize_valid (view limit left) cl hvl
  have rv:=WordHashResizeMode.normalize_valid (view limit right) cr hvr
  have hn:=WordHashResizeMode.normalize_normal (view limit left)
  rw [←normalize_view] at lv hn
  rw [←normalize_view] at rv
  have hc':=WordHashArenaSlots.normalize_aligned limit left right hc
  unfold events
  rw [(WordHashWordArenaCore.normalize_refinement left).1,(WordHashWordArenaCore.normalize_refinement right).1]
  exact normalized_events_coupled limit (normalize left) (normalize right) edit cl cr hl hr lv rv hc' hn

end DynamicLexBFS.WordHashWordCoreSites
