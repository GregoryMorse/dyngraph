module
public import WordHashWordReservation

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordPreparation
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashArenaMode
open WordHashResizeMode (Edit)

structure Request (width : Nat) where
  capacity : Word width
  hash : Word width → Fin capacity.val

def decode {width : Nat} (request : Request width) : WordHashArenaEntry.Request width :=
  ⟨request.capacity.val,request.hash⟩

theorem successful_capacity_fits {width : Nat} (limit capacity : Nat)
    (arena next : WordHashArena.State width) (slot : Bool)
    (hv : WordHashArena.Valid limit arena)
    (hr : WordHashArena.reserve limit capacity arena=some (next,slot)) : capacity<2^width := by
  have h:=WordHashArena.reserve_correct limit capacity arena next slot hv hr
  omega

def prepare {width : Nat} (limit : Word width) (state : State width)
    (supply : Option (Request width)) : Option (State width) × Nat :=
  let normalized:=WordHashWordArenaCore.normalize state
  let current:=normalized.1
  let overhead:=normalized.2+4
  match current.layout with
  | .active _ _ _ _ _ _ => (some current,overhead+2)
  | .single cap hash slot =>
    let context:=environment width 0 cap current.head current.count
    let machine:=WordHashWordErase.entry (singleState current) (word width 0) current.count (word width 0) (word width 0)
    let selected:=WordHashWordResizeTarget.execute context machine
    let beforeSupply:=overhead+30+selected.2+4
    match selected.1 with
    | none => (some current,beforeSupply+2)
    | some destination =>
      match supply with
      | none => (none,beforeSupply+4+2)
      | some request =>
        let comparison : Context width:=⟨request.capacity,destination,word width 0,word width 0⟩
        let same:=test comparison machine (.equal (.metadata .start) (.metadata .capacity))
        let guarded:=beforeSupply+4+8+same.2+1
        if same.1 then
          let reserved:=WordHashWordReservation.execute limit current.arena request.capacity
          match reserved.1 with
          | none => (none,guarded+2+reserved.2+4+2)
          | some (arena,newSlot) =>
            let entered:=WordHashArenaEntry.enter current cap hash slot (decode request) arena newSlot
            let retired:=WordHashWordArenaCore.normalize entered
            (some retired.1,guarded+2+reserved.2+4+20+retired.2+2)
        else (none,guarded+2)

theorem prepare_refinement {width : Nat} (limit : Word width) (state : State width)
    (supply : Option (Request width)) (ho : Owned limit.val state)
    (contents : Nat → Option Nat) (hv : WordHashResizeMode.Valid (view limit.val state) contents) :
    (prepare limit state supply).1=WordHashArenaController.prepare limit.val state (supply.map decode) ∧
    (prepare limit state supply).2≤448 := by
  have hn:=WordHashWordArenaCore.normalize_refinement state
  have hown:=normalize_owned limit.val state ho
  have hvalid:=WordHashResizeMode.normalize_valid (view limit.val state) contents hv
  rw [←normalize_view] at hvalid
  unfold prepare WordHashArenaController.prepare
  dsimp only
  rw [hn.1]
  generalize he : normalize state=current at hown hvalid ⊢
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | active oldCap newCap oldHash newHash oldSlot newSlot =>
    simp only []
    refine ⟨?_,by omega⟩
    first | rfl | exact True.intro
  | single cap hash slot =>
    let s : State width:=⟨arena,.single cap hash slot,head,count,otherHead,otherCount⟩
    change ∃ capacity records,WordHashLazyAPI.Rep hash capacity records (WordHashHeapPut.view (WordHashArena.base limit.val slot) cap (singleState s)) ∧ _ at hvalid
    obtain ⟨capacity,records,hr,_⟩:=hvalid
    have hc:=WordHashWordArenaCore.capacity_eq (WordHashArena.base limit.val slot) cap capacity (singleState s) hash records hr
    subst capacity
    have hl:=(WordHashLazyAPI.layout cap hash records (WordHashHeapPut.view (WordHashArena.base limit.val slot) cap (singleState s)) hr).2.1
    change count.val≤cap at hl
    have claim:=hown.2.2
    change 0<cap ∧ (WordHashArena.get arena slot).val=cap ∧ _ at claim
    have bound : cap≤limit.val :=by have h:=claimed_bound limit.val arena slot hown.1;rw [claim.2.1] at h;exact h
    have hcap:=word_value width cap (by have h:=hown.2.1;omega)
    let context:=environment width 0 cap head count
    let machine:=WordHashWordErase.entry (singleState s) (word width 0) count (word width 0) (word width 0)
    have ht:=WordHashWordResizeTarget.refinement context machine (by have h:=hown.2.1;omega)
      (by dsimp only [context,environment];rw [hcap];have h:=hown.2.1;omega)
      (by dsimp only [context,environment];rw [hcap];exact hl)
    dsimp only [context,machine,s,environment] at ht
    rw [hcap] at ht
    simp only []
    dsimp only [environment]
    cases hs : WordHashLazySchedule.target count.val cap with
    | none =>
      simp only [hs,Option.map_none] at ht
      rw [ht.1]
      simp only []
      refine ⟨?_,by omega⟩
      first | rfl | exact True.intro
    | some destination =>
      have hd:=WordHashWordResizeTarget.selected_lt (width:=width) count.val cap destination (by have h:=hown.2.1;omega)
        (by have h:=hown.2.1;omega) hs
      have hdw:=word_value width destination hd
      simp only [hs,Option.map_some] at ht
      rw [ht.1]
      simp only []
      cases supply with
      | none =>
        simp only [Option.map_none]
        refine ⟨?_,by omega⟩
        first | rfl | exact True.intro
      | some request =>
        simp only [Option.map_some]
        by_cases hm : request.capacity.val=destination
        · simp only [test,evaluate,contextGet,hdw,hm,decide_true,ite_true,decode]
          have hb:=WordHashWordReservation.refinement limit arena request.capacity hown.2.1
          rw [hb.1]
          cases hres : WordHashArena.reserve limit.val request.capacity.val arena with
          | none =>
            simp only [←hm,hres]
            refine ⟨?_,by omega⟩
            first | rfl | exact True.intro
          | some allocated =>
            rcases allocated with ⟨allocatedArena,newSlot⟩
            have hret:=WordHashWordArenaCore.normalize_refinement
              (WordHashArenaEntry.enter s cap hash slot (decode request) allocatedArena newSlot)
            dsimp only [s,decode] at hret
            simp only [←hm,hres]
            refine ⟨?_,by omega⟩
            rw [hret.1]
        · simp only [test,evaluate,contextGet,hdw,hm,decide_false,Bool.false_eq_true,ite_false,decode]
          refine ⟨?_,by omega⟩
          first | rfl | exact True.intro

def step {width : Nat} (limit : Word width) (state : State width) (edit : Edit width)
    (supply : Option (Request width)) : WordHashWordArenaCore.Outcome width :=
  let prepared:=prepare limit state supply
  match prepared.1 with
  | none => ⟨state,false,prepared.2+8,0,0,1,0⟩
  | some next =>
    let out:=WordHashWordArenaCore.execute limit.val next edit
    ⟨out.state,out.accepted,prepared.2+2+out.work+8,out.bankWork,out.transfers,
      1+max 3 out.frames,out.peakBankFrames⟩

theorem step_refinement {width : Nat} (limit : Word width) (state : State width) (edit : Edit width)
    (supply : Option (Request width)) (ho : Owned limit.val state)
    (contents : Nat → Option Nat) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) :
    let out:=step limit state edit supply
    (out.accepted,out.state,out.transfers)=WordHashArenaController.step limit.val state edit (supply.map decode) ∧
    out.work≤800+432*out.transfers+out.bankWork ∧ out.frames≤out.transfers+4+out.peakBankFrames := by
  have hp:=prepare_refinement limit state supply ho contents hv
  unfold step WordHashArenaController.step
  dsimp only
  rw [hp.1]
  cases hs : WordHashArenaController.prepare limit.val state (supply.map decode) with
  | none =>
    simp only []
    refine ⟨?_,by omega,by omega⟩
    first | rfl | exact True.intro
  | some next =>
    have hn:=WordHashArenaController.prepare_sound limit.val state ho contents hv hb (supply.map decode) next hs
    have hc:=WordHashWordArenaCore.refinement limit.val next edit hn.1 contents hn.2.1
    simp only []
    exact ⟨hc.1,by have h:=hc.2.1;omega,by have h:=hc.2.2;omega⟩

theorem step_correct {width : Nat} (limit : Word width) (state : State width) (edit : Edit width)
    (supply : Option (Request width)) (ho : Owned limit.val state)
    (contents : Nat → Option Nat) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) :
    let out:=step limit state edit supply
    Owned limit.val out.state ∧ WordHashResizeMode.Valid (view limit.val out.state)
      (if out.accepted then WordHashResizeMode.effect contents edit else contents) ∧
      WordHashCapacity.Budget (view limit.val out.state) ∧ out.transfers≤4 := by
  have he:=(step_refinement limit state edit supply ho contents hv hb).1
  have hreply:=congrArg Prod.fst he
  have hstate:=congrArg (fun result=>result.2.1) he
  have hcalls:=congrArg (fun result=>result.2.2) he
  dsimp only at hreply hstate hcalls
  dsimp only
  rw [hreply,hstate,hcalls]
  exact WordHashArenaController.step_correct limit.val state ho contents hv hb edit (supply.map decode)

end DynamicLexBFS.WordHashWordPreparation
