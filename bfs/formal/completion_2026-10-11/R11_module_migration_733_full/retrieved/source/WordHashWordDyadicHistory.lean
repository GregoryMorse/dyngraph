module
public import WordHashDyadicCaps

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordDyadicHistory
open WordHashLookupPacket WordHashArenaMode WordHashArenaEpoch WordHashDyadicCaps
open WordHashWordEpochHistory WordHashWordCallEpochHistory WordHashWordControllerCalls
open WordHashResizeMode (Edit)

theorem prepare_birth_caps {width : Nat} (limit : Nat) (state : State width) (supply : Option (Descriptor width))
    (ho : Owned limit state) (hd : StateDyadic state) : CreationCaps limit (prepareBirth limit state supply) := by
  have hown:=normalize_owned limit state ho
  have hdyadic:=normalize_dyadic state hd
  unfold prepareBirth WordHashArenaController.prepare
  dsimp only
  generalize he : normalize state=current at hown hdyadic ⊢
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | active oc nc oh nh os ns => exact True.intro
  | single cap hash slot =>
    let s : State width:=⟨arena,.single cap hash slot,head,count,otherHead,otherCount⟩
    have hcap : Dyadic cap:=hdyadic
    cases ht : WordHashLazySchedule.target count.val cap with
    | none => simp only [ht,birth,ite_true,CreationCaps]
    | some destination =>
      simp only [ht]
      cases supply with
      | none => exact True.intro
      | some request =>
        by_cases hdest : request.cap=destination
        · subst destination
          simp only [ite_true]
          cases hr : WordHashArena.reserve limit request.cap arena with
          | none => exact True.intro
          | some allocated =>
            rcases allocated with ⟨newArena,newSlot⟩
            have hnew:=WordHashArenaEntry.enter_owned limit s cap hash slot rfl hown request newArena newSlot hr
            have hne : slot≠newSlot:=hnew.2.2.2.2.1
            have hb:=birth_enter cap s hash slot newSlot request newArena rfl hne
            have hrange:=WordHashArena.reserve_correct limit request.cap arena newArena newSlot hown.1 hr
            dsimp only [s] at hb
            rw [hb]
            exact ⟨target_dyadic count.val cap request.cap hcap ht,hrange.2.1⟩
        · simp only [hdest,ite_false,birth,CreationCaps]

theorem word_birth_caps {width : Nat} (limit : Word width) (state : State width)
    (supply : Option (WordHashWordPreparation.Request width)) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hd : StateDyadic state) : CreationCaps limit.val (wordBirth limit state supply) := by
  rw [word_birth_refinement limit state supply contents ho hv]
  exact prepare_birth_caps limit.val state _ ho hd

theorem history_catalog_caps {width : Nat} (limit : Word width) (next : Nat) (state : State width)
    (names : Names) (catalog : Catalog width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width))) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (ht : Tagged catalog names state)
    (hf : Fresh next catalog) (hc : CatalogCaps limit.val catalog) :
    CatalogCaps limit.val (collect limit next state names catalog requests).2 := by
  induction requests generalizing next state names catalog contents with
  | nil => exact hc
  | cons input rest ih =>
    rcases input with ⟨edit,supply⟩
    have hd:=tagged_state_dyadic limit.val catalog names state hc ht
    have hnew:=record_caps limit.val next (wordBirth limit state supply) catalog hc
      (word_birth_caps limit state supply contents ho hv hd)
    have hp:=WordHashWordPreparation.step_correct limit state edit supply ho contents hv hb
    have he:=word_step_tagged limit next state edit supply catalog names contents ho hv hb ht hf
    exact ih (next+1) _ _ _ _ hp.1 hp.2.1 hp.2.2.1 he.1 he.2 hnew

theorem history_call_caps {width : Nat} (limit : Word width) (next : Nat) (state : State width)
    (names : Names) (catalog : Catalog width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width))) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (ht : Tagged catalog names state)
    (hf : Fresh next catalog) (hc : CatalogCaps limit.val catalog) :
    ∀ call∈historyCalls limit state requests,Dyadic call.cap ∧ call.cap≤limit.val := by
  have hcat:=history_catalog_caps limit next state names catalog requests contents ho hv hb ht hf hc
  have hadm:=history_admitted limit next state names catalog requests contents ho hv hb ht hf
  have hproj:=history_projection limit next state names requests
  intro call hm
  rw [←hproj] at hm
  rcases List.mem_map.mp hm with ⟨entry,hentry,rfl⟩
  exact hcat entry.1 ⟨entry.2.cap,entry.2.hash⟩ (hadm entry hentry)

theorem history_state_dyadic {width : Nat} (limit : Word width) (next : Nat) (state : State width)
    (names : Names) (catalog : Catalog width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width))) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (ht : Tagged catalog names state)
    (hf : Fresh next catalog) (hc : CatalogCaps limit.val catalog) :
    StateDyadic (WordHashArenaSlotController.wordDrive limit state requests).1 := by
  have hcat:=history_catalog_caps limit next state names catalog requests contents ho hv hb ht hf hc
  have htag:=history_tagged limit next state names catalog requests contents ho hv hb ht hf
  exact tagged_state_dyadic limit.val _ _ _ hcat htag.1

theorem initialized_capacities {width : Nat} (limit : Word width) (memory : Word width → Word width)
    (hash : Word width → Fin 4)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width)))
    (hl : 4≤limit.val) (hw : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory hash=some state ∧
      let catalog:=(collect limit 1 state initialNames (initialCatalog hash) requests).2
      CatalogCaps limit.val catalog ∧
      (∀ epoch descriptor,catalog epoch=some descriptor → ∃ bits,2≤bits ∧ bits<width ∧ descriptor.cap=2^bits) ∧
      (∀ call∈historyCalls limit state requests,∃ bits,2≤bits ∧ bits<width ∧ call.cap=2^bits) ∧
      StateDyadic (WordHashArenaSlotController.wordDrive limit state requests).1 ∧
      historyWork limit state requests≤2528*requests.length+WordHashWordBankCalls.charge (historyCalls limit state requests) ∧
      (historyCalls limit state requests).length≤10*requests.length := by
  obtain ⟨state,hi,ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory hash hl hw
  have ht:=initial_tagged limit.val memory hash state hi
  have hf:=initial_fresh hash
  have hc:=initial_catalog_caps limit.val hash hl
  have hcat:=history_catalog_caps limit 1 state initialNames (initialCatalog hash) requests (fun _=>none) ho hv hb ht hf hc
  have hcalls:=history_call_caps limit 1 state initialNames (initialCatalog hash) requests (fun _=>none) ho hv hb ht hf hc
  have hstate:=history_state_dyadic limit 1 state initialNames (initialCatalog hash) requests (fun _=>none) ho hv hb ht hf hc
  have hcost:=history_work_count limit state requests (fun _=>none) ho hv hb
  refine ⟨state,hi,hcat,?_,?_,hstate,hcost.1,hcost.2⟩
  · intro epoch descriptor he
    have hd:=hcat epoch descriptor he
    exact descriptor_bits limit descriptor.cap hd.1 hd.2
  · intro call hm
    have hd:=hcalls call hm
    exact descriptor_bits limit call.cap hd.1 hd.2

end DynamicLexBFS.WordHashWordDyadicHistory
