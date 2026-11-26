module
public import WordHashArenaSlots

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashArenaSlotController
open WordHashLookupPacket WordHashArenaMode WordHashArenaSlots
open WordHashResizeMode (Edit)

theorem core_aligned {width : Nat} (limit : Nat) (left right : State width) (edit : Edit width)
    (cl cr : Nat → Option Nat) (hol : Owned limit left) (hor : Owned limit right)
    (hvl : WordHashResizeMode.Valid (view limit left) cl) (hvr : WordHashResizeMode.Valid (view limit right) cr)
    (hc : Aligned limit left right) :
    (WordHashArenaCore.core limit left edit).1=(WordHashArenaCore.core limit right edit).1 ∧
      Aligned limit (WordHashArenaCore.core limit left edit).2.1 (WordHashArenaCore.core limit right edit).2.1 ∧
      (WordHashArenaCore.core limit left edit).2.2=(WordHashArenaCore.core limit right edit).2.2 := by
  have ha:=normalize_aligned limit left right hc
  have hl:=normalize_owned limit left hol
  have hr:=normalize_owned limit right hor
  have lv:=WordHashResizeMode.normalize_valid (view limit left) cl hvl
  have rv:=WordHashResizeMode.normalize_valid (view limit right) cr hvr
  have ln:=WordHashResizeMode.normalize_normal (view limit left)
  rw [←normalize_view] at lv ln
  rw [←normalize_view] at rv
  unfold WordHashArenaCore.core
  dsimp only
  generalize le : normalize left=l at hl lv ln ha ⊢
  generalize re : normalize right=r at hr rv ha ⊢
  rcases l with ⟨la,llayout,lhead,lcount,loh,loc⟩
  rcases r with ⟨ra,rlayout,rhead,rcount,roh,roc⟩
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
      have hw:=WordHashHeapFields.configured_end limit cap slot hb hl.2.1
      cases edit with
      | put key value =>
        have pl:=WordHashHeapPut.put_refinement (WordHashArena.base limit slot) cap (singleState l) lhash key value hw
        have pr:=WordHashHeapPut.put_refinement (WordHashArena.base limit slot) cap (singleState r) rhash key value hw
        have hp:=WordHashWordSlotPut.lazy_put_coupled cap lhash rhash lrecords rrecords _ _ key value lrep rrep hbank
        rw [←pl,←pr] at hp
        dsimp only [l,r] at pl pr
        simp only []
        cases lp : WordHashHeapPut.put (WordHashArena.base limit slot) cap (singleState l) lhash key value with
        | none =>
          cases rp : WordHashHeapPut.put (WordHashArena.base limit slot) cap (singleState r) rhash key value with
          | none =>
            dsimp only [l,r] at lp rp
            simp only []
            exact ⟨True.intro,ha,True.intro⟩
          | some stored =>
            simp only [lp,rp,Option.map_none,Option.map_some,Option.isSome_none,Option.isSome_some] at hp
            cases hp.1
        | some stored =>
          cases rp : WordHashHeapPut.put (WordHashArena.base limit slot) cap (singleState r) rhash key value with
          | none =>
            simp only [lp,rp,Option.map_none,Option.map_some,Option.isSome_none,Option.isSome_some] at hp
            cases hp.1
          | some changed =>
            simp only [lp,rp,Option.map_some,Option.getD_some] at hp
            have hresult:=single_results_aligned limit cap l r lhash rhash slot stored changed rfl rfl ha.1 ha.2.1 hp.2
            dsimp only [l,r] at lp rp
            simp only []
            exact ⟨True.intro,hresult,True.intro⟩
      | erase key =>
        have hp:=WordHashWordSlotTrace.lazy_erase_coupled cap lhash rhash lrecords rrecords _ _ key lrep rrep hbank
        rw [←WordHashHeapErase.erase_refinement (WordHashArena.base limit slot) cap (singleState l) lhash key hw,
          ←WordHashHeapErase.erase_refinement (WordHashArena.base limit slot) cap (singleState r) rhash key hw] at hp
        have hresult:=single_results_aligned limit cap l r lhash rhash slot _ _ rfl rfl ha.1 ha.2.1 hp
        simp only []
        exact ⟨True.intro,hresult,True.intro⟩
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
      have how:=WordHashHeapFields.configured_end limit oc os hob hl.2.1
      have hnw:=WordHashHeapFields.configured_end limit nc ns hnb hl.2.1
      have hsep:=lane_separation limit oc nc os ns hob hnb claim.2.2.1
      cases edit with
      | put key value =>
        have hlen:=(WordHashLazyAPI.layout nc lnHash nl _ lrep.2.1).1
        change loc.val=nl.length at hlen
        change 0<lcount.val at ln
        change 4*(lcount.val+loc.val)+lcount.val≤4*nc at slack
        have room : nl.length<nc :=by omega
        have hp:=WordHashSlotSchedule.scheduled_put_coupled oc nc lo ro lnHash rn ol nl orr nr _ _ key value lrep rrep hpair room
        have lv:=WordHashHeapSchedule.scheduled_put_refinement (WordHashArena.base limit os) oc
          (WordHashArena.base limit ns) nc (dualState l) lo lnHash key value how hnw hsep
        have rv:=WordHashHeapSchedule.scheduled_put_refinement (WordHashArena.base limit os) oc
          (WordHashArena.base limit ns) nc (dualState r) ro rn key value how hnw hsep
        have lr:=congrArg Prod.fst lv;have rr:=congrArg Prod.fst rv
        have ls:=congrArg (fun result=>result.2.1) lv;have rs:=congrArg (fun result=>result.2.1) rv
        have lc:=congrArg (fun result=>result.2.2) lv;have rc:=congrArg (fun result=>result.2.2) rv
        dsimp only at lr rr ls rs lc rc
        have hp' : WordHashPairedSlots.Paired oc nc
            (WordHashHeapMigration.view (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc
              (WordHashHeapSchedule.scheduledPut (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState l) lo lnHash key value).2.1)
            (WordHashHeapMigration.view (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc
              (WordHashHeapSchedule.scheduledPut (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState r) ro rn key value).2.1) :=by rw [ls,rs];exact hp.2.1
        have hresult:=dual_results_aligned limit oc nc l r lo ro lnHash rn os ns _ _ rfl rfl ha.1 ha.2.1 hp'
        have hfinal:=normalize_aligned limit _ _ hresult
        dsimp only [l,r] at lr rr lc rc
        simp only []
        rw [lr,rr,lc,rc]
        exact ⟨hp.1,hfinal,hp.2.2⟩
      | erase key =>
        have hp:=WordHashSlotSchedule.scheduled_erase_coupled oc nc lo ro lnHash rn ol nl orr nr _ _ key lrep rrep hpair
        have lv:=WordHashHeapSchedule.scheduled_erase_refinement (WordHashArena.base limit os) oc
          (WordHashArena.base limit ns) nc (dualState l) lo lnHash key how hnw hsep
        have rv:=WordHashHeapSchedule.scheduled_erase_refinement (WordHashArena.base limit os) oc
          (WordHashArena.base limit ns) nc (dualState r) ro rn key how hnw hsep
        have ls:=congrArg Prod.fst lv;have rs:=congrArg Prod.fst rv
        have lc:=congrArg Prod.snd lv;have rc:=congrArg Prod.snd rv
        dsimp only at ls rs lc rc
        have hp' : WordHashPairedSlots.Paired oc nc
            (WordHashHeapMigration.view (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc
              (WordHashHeapSchedule.scheduledErase (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState l) lo lnHash key).1)
            (WordHashHeapMigration.view (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc
              (WordHashHeapSchedule.scheduledErase (WordHashArena.base limit os) oc (WordHashArena.base limit ns) nc (dualState r) ro rn key).1) :=by rw [ls,rs];exact hp.1
        have hresult:=dual_results_aligned limit oc nc l r lo ro lnHash rn os ns _ _ rfl rfl ha.1 ha.2.1 hp'
        have hfinal:=normalize_aligned limit _ _ hresult
        dsimp only [l,r] at lc rc
        simp only []
        rw [lc,rc]
        exact ⟨True.intro,hfinal,hp.2⟩

def Supplies {width : Nat} : Option (WordHashArenaEntry.Request width) → Option (WordHashArenaEntry.Request width) → Prop
  | none,none => True
  | some left,some right => left.cap=right.cap
  | _,_ => False

def OptionalAligned {width : Nat} (limit : Nat) : Option (State width) → Option (State width) → Prop
  | none,none => True
  | some left,some right => Aligned limit left right
  | _,_ => False

theorem prepare_aligned {width : Nat} (limit : Nat) (left right : State width)
    (ls rs : Option (WordHashArenaEntry.Request width)) (hol : Owned limit left) (hor : Owned limit right)
    (hc : Aligned limit left right) (hs : Supplies ls rs) :
    OptionalAligned limit (WordHashArenaController.prepare limit left ls) (WordHashArenaController.prepare limit right rs) := by
  have ha:=normalize_aligned limit left right hc
  have hl:=normalize_owned limit left hol
  have hr:=normalize_owned limit right hor
  unfold WordHashArenaController.prepare
  dsimp only
  generalize le : normalize left=l at hl ha ⊢
  generalize re : normalize right=r at hr ha ⊢
  rcases l with ⟨la,llayout,lhead,lcount,loh,loc⟩
  rcases r with ⟨ra,rlayout,rhead,rcount,roh,roc⟩
  have hshape:=ha.2.2
  cases llayout with
  | active oc nc oh nh os ns =>
    cases rlayout with
    | single cap hash slot => cases hshape
    | active roc rnc ro rn ros rns => exact ha
  | single cap lhash slot =>
    cases rlayout with
    | active oc nc oh nh os ns => cases hshape
    | single rcap rhash rslot =>
      change cap=rcap ∧ slot=rslot ∧ _ at hshape
      obtain ⟨he,hf,hbank⟩:=hshape
      subst rcap;subst rslot
      let l : State width:=⟨la,.single cap lhash slot,lhead,lcount,loh,loc⟩
      let r : State width:=⟨ra,.single cap rhash slot,rhead,rcount,roh,roc⟩
      have hcount : lcount.val=rcount.val:=hbank.1
      simp only []
      rw [hcount]
      cases ht : WordHashLazySchedule.target rcount.val cap with
      | none => exact ha
      | some destination =>
        cases ls with
        | none => cases rs <;> first | exact True.intro | cases hs
        | some request =>
          cases rs with
          | none => cases hs
          | some other =>
            rcases request with ⟨requested,newHash⟩
            rcases other with ⟨otherCap,otherHash⟩
            change requested=otherCap at hs
            subst otherCap
            by_cases hd : requested=destination
            · subst destination
              simp only [ite_true]
              have hm:=reservation_registers limit requested la ra ha.1 ha.2.1
              cases lp : WordHashArena.reserve limit requested la with
              | none =>
                cases rp : WordHashArena.reserve limit requested ra with
                | none => exact True.intro
                | some allocated => simp only [lp,rp,Option.map_none,Option.map_some] at hm;cases hm
              | some allocated =>
                rcases allocated with ⟨newLeft,leftSlot⟩
                cases rp : WordHashArena.reserve limit requested ra with
                | none => simp only [lp,rp,Option.map_none,Option.map_some] at hm;cases hm
                | some allocated =>
                  rcases allocated with ⟨newRight,rightSlot⟩
                  simp only [lp,rp,Option.map_some] at hm
                  have he:=congrArg (fun pair=>pair.2.2) (Option.some.inj hm)
                  dsimp only at he
                  subst rightSlot
                  have hi:=enter_aligned limit cap requested l r lhash rhash newHash otherHash slot leftSlot newLeft newRight rfl rfl hl hr ha lp rp
                  exact normalize_aligned limit _ _ hi
            · simp only [hd,ite_false]
              exact True.intro

theorem step_aligned {width : Nat} (limit : Nat) (left right : State width) (edit : Edit width)
    (ls rs : Option (WordHashArenaEntry.Request width)) (cl cr : Nat → Option Nat)
    (hol : Owned limit left) (hor : Owned limit right)
    (hvl : WordHashResizeMode.Valid (view limit left) cl) (hvr : WordHashResizeMode.Valid (view limit right) cr)
    (hbl : WordHashCapacity.Budget (view limit left)) (hbr : WordHashCapacity.Budget (view limit right))
    (hc : Aligned limit left right) (hs : Supplies ls rs) :
    (WordHashArenaController.step limit left edit ls).1=(WordHashArenaController.step limit right edit rs).1 ∧
      Aligned limit (WordHashArenaController.step limit left edit ls).2.1 (WordHashArenaController.step limit right edit rs).2.1 ∧
      (WordHashArenaController.step limit left edit ls).2.2=(WordHashArenaController.step limit right edit rs).2.2 := by
  have hp:=prepare_aligned limit left right ls rs hol hor hc hs
  unfold WordHashArenaController.step
  cases lp : WordHashArenaController.prepare limit left ls with
  | none =>
    cases rp : WordHashArenaController.prepare limit right rs with
    | none => exact ⟨rfl,hc,rfl⟩
    | some next => simp only [lp,rp,OptionalAligned] at hp
  | some next =>
    cases rp : WordHashArenaController.prepare limit right rs with
    | none => simp only [lp,rp,OptionalAligned] at hp
    | some other =>
      simp only [lp,rp,OptionalAligned] at hp
      have hl:=WordHashArenaController.prepare_sound limit left hol cl hvl hbl ls next lp
      have hr:=WordHashArenaController.prepare_sound limit right hor cr hvr hbr rs other rp
      exact core_aligned limit next other edit cl cr hl.1 hr.1 hl.2.1 hr.2.1 hp

def leftInputs {width : Nat} (requests : List (Edit width × Option (WordHashArenaEntry.Request width) × Option (WordHashArenaEntry.Request width))) :=
  requests.map (fun input=>(input.1,input.2.1))

def rightInputs {width : Nat} (requests : List (Edit width × Option (WordHashArenaEntry.Request width) × Option (WordHashArenaEntry.Request width))) :=
  requests.map (fun input=>(input.1,input.2.2))

theorem history_aligned {width : Nat} (limit : Nat) (left right : State width)
    (requests : List (Edit width × Option (WordHashArenaEntry.Request width) × Option (WordHashArenaEntry.Request width)))
    (cl cr : Nat → Option Nat) (hol : Owned limit left) (hor : Owned limit right)
    (hvl : WordHashResizeMode.Valid (view limit left) cl) (hvr : WordHashResizeMode.Valid (view limit right) cr)
    (hbl : WordHashCapacity.Budget (view limit left)) (hbr : WordHashCapacity.Budget (view limit right))
    (hc : Aligned limit left right) (hs : ∀ input∈requests,Supplies input.2.1 input.2.2) :
    Aligned limit (WordHashArenaController.drive limit left (leftInputs requests)).1
        (WordHashArenaController.drive limit right (rightInputs requests)).1 ∧
      (WordHashArenaController.drive limit left (leftInputs requests)).2=
        (WordHashArenaController.drive limit right (rightInputs requests)).2 := by
  induction requests generalizing left right cl cr with
  | nil => exact ⟨hc,rfl⟩
  | cons input rest ih =>
    rcases input with ⟨edit,ls,rs⟩
    have hmatch:=hs _ (List.mem_cons_self)
    have he:=step_aligned limit left right edit ls rs cl cr hol hor hvl hvr hbl hbr hc hmatch
    have hl:=WordHashArenaController.step_correct limit left hol cl hvl hbl edit ls
    have hr:=WordHashArenaController.step_correct limit right hor cr hvr hbr edit rs
    have ht:=ih _ _ _ _ hl.1 hr.1 hl.2.1 hr.2.1 hl.2.2.1 hr.2.2.1 he.2.1
      (by intro item hm;exact hs item (List.mem_cons_of_mem _ hm))
    dsimp only [leftInputs,rightInputs] at ht
    refine ⟨ht.1,?_⟩
    simp only [leftInputs,rightInputs,List.map,WordHashArenaController.drive]
    have hreply : ((WordHashArenaController.step limit left edit ls).1,(WordHashArenaController.step limit left edit ls).2.2)=
        ((WordHashArenaController.step limit right edit rs).1,(WordHashArenaController.step limit right edit rs).2.2) :=Prod.ext he.1 he.2.2
    rw [hreply,ht.2]

theorem word_step_aligned {width : Nat} (limit : Word width) (left right : State width) (edit : Edit width)
    (ls rs : Option (WordHashWordPreparation.Request width)) (cl cr : Nat → Option Nat)
    (hol : Owned limit.val left) (hor : Owned limit.val right)
    (hvl : WordHashResizeMode.Valid (view limit.val left) cl) (hvr : WordHashResizeMode.Valid (view limit.val right) cr)
    (hbl : WordHashCapacity.Budget (view limit.val left)) (hbr : WordHashCapacity.Budget (view limit.val right))
    (hc : Aligned limit.val left right) (hs : Supplies (ls.map WordHashWordPreparation.decode) (rs.map WordHashWordPreparation.decode)) :
    let l:=WordHashWordPreparation.step limit left edit ls
    let r:=WordHashWordPreparation.step limit right edit rs
    l.accepted=r.accepted ∧ Aligned limit.val l.state r.state ∧ l.transfers=r.transfers := by
  have le:=(WordHashWordPreparation.step_refinement limit left edit ls hol cl hvl hbl).1
  have re:=(WordHashWordPreparation.step_refinement limit right edit rs hor cr hvr hbr).1
  have lr:=congrArg Prod.fst le;have rr:=congrArg Prod.fst re
  have lst:=congrArg (fun result=>result.2.1) le;have rst:=congrArg (fun result=>result.2.1) re
  have lc:=congrArg (fun result=>result.2.2) le;have rc:=congrArg (fun result=>result.2.2) re
  dsimp only at lr rr lst rst lc rc
  dsimp only
  rw [lr,rr,lst,rst,lc,rc]
  exact step_aligned limit.val left right edit _ _ cl cr hol hor hvl hvr hbl hbr hc hs

def wordDrive {width : Nat} (limit : Word width) (state : State width) :
    List (Edit width × Option (WordHashWordPreparation.Request width)) → State width × List (Bool × Nat)
  | [] => (state,[])
  | (edit,supply)::rest =>
    let out:=WordHashWordPreparation.step limit state edit supply
    let tail:=wordDrive limit out.state rest
    (tail.1,(out.accepted,out.transfers)::tail.2)

theorem word_drive_refinement {width : Nat} (limit : Word width) (state : State width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width)))
    (contents : Nat → Option Nat) (ho : Owned limit.val state)
    (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) :
    wordDrive limit state requests=WordHashArenaController.drive limit.val state
      (requests.map (fun input=>(input.1,input.2.map WordHashWordPreparation.decode))) := by
  induction requests generalizing state contents with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,supply⟩
    have he:=(WordHashWordPreparation.step_refinement limit state edit supply ho contents hv hb).1
    have hc:=WordHashWordPreparation.step_correct limit state edit supply ho contents hv hb
    have hr:=congrArg Prod.fst he
    have hs:=congrArg (fun result=>result.2.1) he
    have hn:=congrArg (fun result=>result.2.2) he
    dsimp only at hr hs hn
    have ht:=ih _ _ hc.1 hc.2.1 hc.2.2.1
    simp only [wordDrive,List.map,WordHashArenaController.drive]
    rw [←hr,←hs,←hn]
    exact congrArg (fun tail : State width × List (Bool × Nat)=>
      (tail.1,((WordHashWordPreparation.step limit state edit supply).accepted,
        (WordHashWordPreparation.step limit state edit supply).transfers)::tail.2)) ht

def wordLeftInputs {width : Nat} (requests : List (Edit width × Option (WordHashWordPreparation.Request width) × Option (WordHashWordPreparation.Request width))) :=
  requests.map (fun input=>(input.1,input.2.1))

def wordRightInputs {width : Nat} (requests : List (Edit width × Option (WordHashWordPreparation.Request width) × Option (WordHashWordPreparation.Request width))) :=
  requests.map (fun input=>(input.1,input.2.2))

def rawRequests {width : Nat} (requests : List (Edit width × Option (WordHashWordPreparation.Request width) × Option (WordHashWordPreparation.Request width))) :=
  requests.map (fun input=>(input.1,input.2.1.map WordHashWordPreparation.decode,input.2.2.map WordHashWordPreparation.decode))

theorem word_history_aligned {width : Nat} (limit : Word width) (left right : State width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width) × Option (WordHashWordPreparation.Request width)))
    (cl cr : Nat → Option Nat) (hol : Owned limit.val left) (hor : Owned limit.val right)
    (hvl : WordHashResizeMode.Valid (view limit.val left) cl) (hvr : WordHashResizeMode.Valid (view limit.val right) cr)
    (hbl : WordHashCapacity.Budget (view limit.val left)) (hbr : WordHashCapacity.Budget (view limit.val right))
    (hc : Aligned limit.val left right)
    (hs : ∀ input∈requests,Supplies (input.2.1.map WordHashWordPreparation.decode) (input.2.2.map WordHashWordPreparation.decode)) :
    Aligned limit.val (wordDrive limit left (wordLeftInputs requests)).1 (wordDrive limit right (wordRightInputs requests)).1 ∧
      (wordDrive limit left (wordLeftInputs requests)).2=(wordDrive limit right (wordRightInputs requests)).2 := by
  rw [word_drive_refinement limit left _ cl hol hvl hbl,word_drive_refinement limit right _ cr hor hvr hbr]
  have hraw : ∀ input∈rawRequests requests,Supplies input.2.1 input.2.2 :=by
    intro input hm
    obtain ⟨source,hsource,rfl⟩:=List.mem_map.mp hm
    exact hs source hsource
  have he:=history_aligned limit.val left right (rawRequests requests) cl cr hol hor hvl hvr hbl hbr hc hraw
  simpa only [leftInputs,rightInputs,wordLeftInputs,wordRightInputs,rawRequests,List.map_map,Function.comp_def] using he

theorem initialized_word_history {width : Nat} (limit : Word width) (lm rm : Word width → Word width)
    (lh rh : Word width → Fin 4)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width) × Option (WordHashWordPreparation.Request width)))
    (hl : 4≤limit.val) (hw : 14*limit.val+7<2^width)
    (hs : ∀ input∈requests,Supplies (input.2.1.map WordHashWordPreparation.decode) (input.2.2.map WordHashWordPreparation.decode)) :
    ∃ left right,WordHashArenaInitialized.initial limit.val lm lh=some left ∧
      WordHashArenaInitialized.initial limit.val rm rh=some right ∧
      Aligned limit.val (wordDrive limit left (wordLeftInputs requests)).1 (wordDrive limit right (wordRightInputs requests)).1 ∧
      (wordDrive limit left (wordLeftInputs requests)).2=(wordDrive limit right (wordRightInputs requests)).2 := by
  obtain ⟨left,right,li,ri,hc,hol,hor,hvl,hvr,hbl,hbr⟩:=initial_aligned limit.val lm rm lh rh hl hw
  have hh:=word_history_aligned limit left right requests (fun _=>none) (fun _=>none) hol hor hvl hvr hbl hbr hc hs
  exact ⟨left,right,li,ri,hh⟩

end DynamicLexBFS.WordHashArenaSlotController
