module
public import WordHashWordEraseSchedule
public import WordHashArenaController

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordArenaCore
open WordHashLookupPacket WordHashWordFields WordHashArenaMode
open WordHashResizeMode (Edit)

theorem capacity_eq {width buckets : Nat} (start cap capacity : Nat) (bank : WordHashHeapPut.State width)
    (hash : Word width → Fin buckets) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash capacity records (WordHashHeapPut.view start cap bank)) : capacity=cap := by
  have h:=hr.data_size
  simp only [WordHashHeapPut.view,WordHashHeapBank.project,WordHashHeapFields.window,
    WordHashHeapFields.span,WordHashArenaSupply.slice,Array.size_ofFn] at h
  omega

theorem strict_end {width : Nat} (limit cap : Nat) (slot : Bool) (hc : cap≤limit)
    (hw : 14*limit+7<2^width) : WordHashArena.base limit slot+7*cap<2^width := by
  cases slot <;> simp [WordHashArena.base] <;> omega

-- Selected field/control accounting: layout dispatch 4; count test 4;
-- release zero/slot write and branch 6; layout/counter moves 12; return 4.
def normalize {width : Nat} (state : State width) : State width × Nat :=
  match state.layout with
  | .single _ _ _ => (state,4)
  | .active _ newCap _ newHash oldSlot newSlot =>
    if state.count.val=0 then
      ({state with arena:=WordHashArena.release state.arena oldSlot,layout:=.single newCap newHash newSlot,head:=state.otherHead,count:=state.otherCount},30)
    else (state,8)

theorem normalize_refinement {width : Nat} (state : State width) :
    (normalize state).1=WordHashArenaMode.normalize state ∧ (normalize state).2≤32 := by
  cases hl : state.layout with
  | single cap hash slot => simp [normalize,WordHashArenaMode.normalize,hl]
  | active oldCap newCap oldHash newHash oldSlot newSlot =>
    by_cases hz : state.count.val=0 <;> simp [normalize,WordHashArenaMode.normalize,hl,hz]

structure Outcome (width : Nat) where
  state : State width
  accepted : Bool
  work : Nat
  bankWork : Nat
  transfers : Nat
  frames : Nat
  peakBankFrames : Nat

def execute {width : Nat} (limit : Nat) (state : State width) (edit : Edit width) : Outcome width :=
  let current:=(normalize state).1
  let overhead:=(normalize state).2+4
  match current.layout,edit with
  | .single cap hash slot,.put key value =>
    let placed:=WordHashWordPut.execute (environment width (WordHashArena.base limit slot) cap current.head current.count) value
      (WordHashWordErase.entry (singleState current) (word width (hash key).val) current.count key (word width 0))
    let work:=overhead+30+placed.work+4+4+8
    match WordHashWordPut.value placed with
    | none => ⟨singleResult current (WordHashWordInsert.result placed.machine),false,work,placed.work,0,1+max 2 placed.frames,placed.frames⟩
    | some stored => ⟨singleResult current stored,true,work,placed.work,0,1+max 2 placed.frames,placed.frames⟩
  | .single cap hash slot,.erase key =>
    let removed:=WordHashWordErase.execute (WordHashArena.base limit slot) cap current.head current.count hash
      (WordHashWordErase.entry (singleState current) (word width (hash key).val) current.count key (word width 0))
    ⟨singleResult current removed.bank,true,overhead+30+removed.work+4+8,removed.work,0,1+max 2 removed.frames,removed.frames⟩
  | .active oldCap newCap oldHash newHash oldSlot newSlot,.put key value =>
    let changed:=WordHashWordMigrationBatch.scheduledPut (WordHashArena.base limit oldSlot) oldCap
      (WordHashArena.base limit newSlot) newCap (dualState current) oldHash newHash key value
    let retired:=normalize (dualResult current changed.result.state)
    ⟨retired.1,changed.accepted,overhead+24+changed.result.work+retired.2+8,
      changed.result.putWork+changed.result.eraseWork,changed.result.transfers,
      1+max 2 changed.result.frames,changed.result.peakBankFrames⟩
  | .active oldCap newCap oldHash newHash oldSlot newSlot,.erase key =>
    let changed:=WordHashWordEraseSchedule.scheduledErase (WordHashArena.base limit oldSlot) oldCap
      (WordHashArena.base limit newSlot) newCap (dualState current) oldHash newHash key
    let retired:=normalize (dualResult current changed.state)
    ⟨retired.1,true,overhead+24+changed.work+retired.2+8,changed.putWork+changed.eraseWork,
      changed.transfers,1+max 2 changed.frames,changed.peakBankFrames⟩

theorem refinement {width : Nat} (limit : Nat) (state : State width) (edit : Edit width)
    (ho : Owned limit state) (contents : Nat → Option Nat)
    (hv : WordHashResizeMode.Valid (view limit state) contents) :
    let out:=execute limit state edit
    (out.accepted,out.state,out.transfers)=WordHashArenaCore.core limit state edit ∧
    out.work≤320+432*out.transfers+out.bankWork ∧
    out.frames≤out.transfers+3+out.peakBankFrames := by
  have hn:=normalize_refinement state
  have hown:=normalize_owned limit state ho
  have hvalid:=WordHashResizeMode.normalize_valid (view limit state) contents hv
  have hnormal:=WordHashResizeMode.normalize_normal (view limit state)
  rw [←normalize_view] at hvalid hnormal
  dsimp only
  unfold execute WordHashArenaCore.core
  rw [hn.1]
  generalize he : WordHashArenaMode.normalize state=current at hown hvalid hnormal ⊢
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | single cap hash slot =>
    let s : State width:=⟨arena,.single cap hash slot,head,count,otherHead,otherCount⟩
    change ∃ capacity records,WordHashLazyAPI.Rep hash capacity records (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState s)) ∧ _ at hvalid
    obtain ⟨capacity,records,hr,_⟩:=hvalid
    have hc:=capacity_eq (WordHashArena.base limit slot) cap capacity (singleState s) hash records hr
    subst capacity
    have claim:=hown.2.2
    change 0<cap ∧ (WordHashArena.get arena slot).val=cap ∧ _ at claim
    have bound : cap≤limit :=by have h:=claimed_bound limit arena slot hown.1;rw [claim.2.1] at h;exact h
    have hw:=strict_end limit cap slot bound hown.2.1
    cases edit with
    | put key value =>
      let input:=WordHashWordErase.entry (singleState s) (word width (hash key).val) count key (word width 0)
      have hp:=WordHashWordPut.refinement (WordHashArena.base limit slot) cap head count value input hash records hr rfl hw
      dsimp only at hp
      simp only []
      generalize hout : WordHashWordPut.execute (environment width (WordHashArena.base limit slot) cap head count) value input=placed at hp ⊢
      cases ha : WordHashWordPut.value placed with
      | none =>
        have hraw : WordHashHeapPut.put (WordHashArena.base limit slot) cap (singleState s) hash key value=none :=hp.1.symm.trans ha
        have hrejected : WordHashWordPut.value (WordHashWordPut.execute (environment width (WordHashArena.base limit slot) cap head count) value input)=none :=by rw [hout];exact ha
        have hkeep:=WordHashWordPut.reject_preserves (WordHashArena.base limit slot) cap head count value input hash records hr rfl hw hrejected
        rw [hout] at hkeep
        dsimp only [s] at hraw
        simp only [hraw,hkeep]
        refine ⟨?_,by omega,by omega⟩
        first | rfl | exact True.intro
      | some stored =>
        have hraw : WordHashHeapPut.put (WordHashArena.base limit slot) cap (singleState s) hash key value=some stored :=hp.1.symm.trans ha
        dsimp only [s] at hraw
        simp only [hraw]
        refine ⟨?_,by omega,by omega⟩
        first | rfl | exact True.intro
    | erase key =>
      have hp:=WordHashWordErase.refinement (WordHashArena.base limit slot) cap head count
        (WordHashWordErase.entry (singleState s) (word width (hash key).val) count key (word width 0)) hash records hr rfl hw
      simp only []
      refine ⟨?_,by omega,by omega⟩
      rw [hp.1]
      rfl
  | active oldCap newCap oldHash newHash oldSlot newSlot =>
    let s : State width:=⟨arena,.active oldCap newCap oldHash newHash oldSlot newSlot,head,count,otherHead,otherCount⟩
    change ∃ oc nc old new,WordHashLazyMigration.Rep oldHash newHash oc nc old new
      (WordHashHeapMigration.view (WordHashArena.base limit oldSlot) oldCap (WordHashArena.base limit newSlot) newCap (dualState s)) ∧ _ at hvalid
    obtain ⟨oc,nc,old,new,hr,_,slack⟩:=hvalid
    have hoc:=capacity_eq (WordHashArena.base limit oldSlot) oldCap oc (WordHashHeapMigration.oldState (dualState s)) oldHash old hr.1
    have hnc:=capacity_eq (WordHashArena.base limit newSlot) newCap nc (WordHashHeapMigration.newState (dualState s)) newHash new hr.2.1
    subst oc;subst nc
    have claim:=hown.2.2
    change 0<oldCap ∧ 0<newCap ∧ oldSlot≠newSlot ∧ (WordHashArena.get arena oldSlot).val=oldCap ∧ (WordHashArena.get arena newSlot).val=newCap at claim
    have hob : oldCap≤limit :=by have h:=claimed_bound limit arena oldSlot hown.1;rw [claim.2.2.2.1] at h;exact h
    have hnb : newCap≤limit :=by have h:=claimed_bound limit arena newSlot hown.1;rw [claim.2.2.2.2] at h;exact h
    have how:=strict_end limit oldCap oldSlot hob hown.2.1
    have hnw:=strict_end limit newCap newSlot hnb hown.2.1
    have hsep:=lane_separation limit oldCap newCap oldSlot newSlot hob hnb claim.2.2.1
    change 0<count.val at hnormal
    change 4*(count.val+otherCount.val)+count.val≤4*newCap at slack
    cases edit with
    | put key value =>
      have hp:=WordHashWordMigrationBatch.scheduled_put_refinement (WordHashArena.base limit oldSlot) oldCap
        (WordHashArena.base limit newSlot) newCap (dualState s) oldHash newHash old new key value hr hnormal slack how hnw hsep
      have hreply:=congrArg Prod.fst hp.1
      have hstate:=congrArg (fun result=>result.2.1) hp.1
      have hcalls:=congrArg (fun result=>result.2.2) hp.1
      dsimp only at hreply hstate hcalls
      have hret:=normalize_refinement (dualResult s (WordHashWordMigrationBatch.scheduledPut (WordHashArena.base limit oldSlot) oldCap
        (WordHashArena.base limit newSlot) newCap (dualState s) oldHash newHash key value).result.state)
      dsimp only [s] at hp hret
      simp only []
      refine ⟨?_,?_,?_⟩
      · rw [hret.1,hreply,hstate,hcalls]
      · have h:=hp.2.2.2.1
        have h':=hret.2
        omega
      · have h:=hp.2.2.2.2.2.2
        omega
    | erase key =>
      have hp:=WordHashWordEraseSchedule.scheduled_refinement (WordHashArena.base limit oldSlot) oldCap
        (WordHashArena.base limit newSlot) newCap (dualState s) oldHash newHash old new key hr how hnw hsep
      have hstate:=congrArg Prod.fst hp.1
      have hcalls:=congrArg Prod.snd hp.1
      dsimp only at hstate hcalls
      have hret:=normalize_refinement (dualResult s (WordHashWordEraseSchedule.scheduledErase (WordHashArena.base limit oldSlot) oldCap
        (WordHashArena.base limit newSlot) newCap (dualState s) oldHash newHash key).state)
      dsimp only [s] at hp hret
      simp only []
      refine ⟨?_,?_,?_⟩
      · rw [hret.1,hstate,hcalls]
      · have h:=hp.2.2.1
        have h':=hret.2
        omega
      · have h:=hp.2.2.2.2.2
        omega

theorem correct {width : Nat} (limit : Nat) (state : State width) (edit : Edit width)
    (ho : Owned limit state) (contents : Nat → Option Nat)
    (hv : WordHashResizeMode.Valid (view limit state) contents) :
    let out:=execute limit state edit
    Owned limit out.state ∧ WordHashResizeMode.Valid (view limit out.state)
      (if out.accepted then WordHashResizeMode.effect contents edit else contents) ∧ out.transfers≤4 := by
  have he:=(refinement limit state edit ho contents hv).1
  have hc:=WordHashArenaCore.core_correct limit state ho contents hv edit
  have hreply:=congrArg Prod.fst he
  have hstate:=congrArg (fun result=>result.2.1) he
  have hcalls:=congrArg (fun result=>result.2.2) he
  dsimp only at hreply hstate hcalls
  dsimp only
  rw [hreply,hstate,hcalls]
  exact hc

-- Preparation remains the checked arena procedure. This step executes the
-- word-backed core on its returned state; no whole-step work bound is asserted.
def step {width : Nat} (limit : Nat) (state : State width) (edit : Edit width)
    (supply : Option (WordHashArenaEntry.Request width)) : Bool × State width × Nat :=
  match WordHashArenaController.prepare limit state supply with
  | none => (false,state,0)
  | some next =>
    let out:=execute limit next edit
    (out.accepted,out.state,out.transfers)

theorem step_refinement {width : Nat} (limit : Nat) (state : State width) (edit : Edit width)
    (supply : Option (WordHashArenaEntry.Request width)) (ho : Owned limit state)
    (contents : Nat → Option Nat) (hv : WordHashResizeMode.Valid (view limit state) contents)
    (hb : WordHashCapacity.Budget (view limit state)) :
    step limit state edit supply=WordHashArenaController.step limit state edit supply := by
  cases hp : WordHashArenaController.prepare limit state supply with
  | none => simp only [step,WordHashArenaController.step,hp]
  | some next =>
    have hn:=WordHashArenaController.prepare_sound limit state ho contents hv hb supply next hp
    simp only [step,WordHashArenaController.step,hp]
    exact (refinement limit next edit hn.1 contents hn.2.1).1

theorem step_correct {width : Nat} (limit : Nat) (state : State width) (edit : Edit width)
    (supply : Option (WordHashArenaEntry.Request width)) (ho : Owned limit state)
    (contents : Nat → Option Nat) (hv : WordHashResizeMode.Valid (view limit state) contents)
    (hb : WordHashCapacity.Budget (view limit state)) :
    Owned limit (step limit state edit supply).2.1 ∧
      WordHashResizeMode.Valid (view limit (step limit state edit supply).2.1)
        (if (step limit state edit supply).1 then WordHashResizeMode.effect contents edit else contents) ∧
      WordHashCapacity.Budget (view limit (step limit state edit supply).2.1) ∧ (step limit state edit supply).2.2≤4 := by
  rw [step_refinement limit state edit supply ho contents hv hb]
  exact WordHashArenaController.step_correct limit state ho contents hv hb edit supply

end DynamicLexBFS.WordHashWordArenaCore
