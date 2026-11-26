import WordHashWordCoreSites

set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordControllerSites
open WordHashLookupPacket WordHashArenaMode
open WordHashResizeMode (Edit)
open WordHashArenaSlotController (Supplies OptionalAligned wordLeftInputs wordRightInputs)

def stepEvents {width : Nat} (limit : Word width) (state : State width) (edit : Edit width)
    (supply : Option (WordHashWordPreparation.Request width)) : List (WordHashWordEraseSites.Event width) :=
  match (WordHashWordPreparation.prepare limit state supply).1 with
  | none => []
  | some prepared => WordHashWordCoreSites.events limit.val prepared edit

theorem step_work_length {width : Nat} (limit : Word width) (state : State width) (edit : Edit width)
    (supply : Option (WordHashWordPreparation.Request width)) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents) :
    let out:=WordHashWordPreparation.step limit state edit supply
    out.work≤1536+560*out.transfers+WordHashWordEraseSites.charge (stepEvents limit state edit supply) ∧
      (stepEvents limit state edit supply).length≤8+5*out.transfers := by
  have hp:=(WordHashWordPreparation.prepare_refinement limit state supply ho contents hv).2
  have hw : 7<2^width:=by have h:=ho.2.1;omega
  cases hs : (WordHashWordPreparation.prepare limit state supply).1 with
  | none =>
    simp only [WordHashWordPreparation.step,stepEvents,hs,WordHashWordEraseSites.charge,List.map,List.sum_nil,List.length_nil]
    exact ⟨by omega,by decide⟩
  | some prepared =>
    have hc:=WordHashWordCoreSites.work_length limit.val prepared edit hw
    dsimp only at hc ⊢
    simp only [WordHashWordPreparation.step,stepEvents,hs]
    exact ⟨by have h:=hc.1;omega,hc.2⟩

theorem step_events_coupled {width : Nat} (limit : Word width) (left right : State width) (edit : Edit width)
    (ls rs : Option (WordHashWordPreparation.Request width)) (cl cr : Nat → Option Nat)
    (hol : Owned limit.val left) (hor : Owned limit.val right)
    (hvl : WordHashResizeMode.Valid (view limit.val left) cl) (hvr : WordHashResizeMode.Valid (view limit.val right) cr)
    (hbl : WordHashCapacity.Budget (view limit.val left)) (hbr : WordHashCapacity.Budget (view limit.val right))
    (hc : WordHashArenaSlots.Aligned limit.val left right)
    (hs : Supplies (ls.map WordHashWordPreparation.decode) (rs.map WordHashWordPreparation.decode)) :
    (stepEvents limit left edit ls).map WordHashWordEraseSites.Event.site=
      (stepEvents limit right edit rs).map WordHashWordEraseSites.Event.site := by
  have pl:=WordHashWordPreparation.prepare_refinement limit left ls hol cl hvl
  have pr:=WordHashWordPreparation.prepare_refinement limit right rs hor cr hvr
  have hp:=WordHashArenaSlotController.prepare_aligned limit.val left right _ _ hol hor hc hs
  unfold stepEvents
  rw [pl.1,pr.1]
  cases ll : WordHashArenaController.prepare limit.val left (ls.map WordHashWordPreparation.decode) with
  | none =>
    cases rr : WordHashArenaController.prepare limit.val right (rs.map WordHashWordPreparation.decode) with
    | none => rfl
    | some prepared => simp only [ll,rr,OptionalAligned] at hp
  | some prepared =>
    cases rr : WordHashArenaController.prepare limit.val right (rs.map WordHashWordPreparation.decode) with
    | none => simp only [ll,rr,OptionalAligned] at hp
    | some other =>
      simp only [ll,rr,OptionalAligned] at hp
      have hl:=WordHashArenaController.prepare_sound limit.val left hol cl hvl hbl _ prepared ll
      have hr:=WordHashArenaController.prepare_sound limit.val right hor cr hvr hbr _ other rr
      exact WordHashWordCoreSites.events_coupled limit.val prepared other edit cl cr hl.1 hr.1 hl.2.1 hr.2.1 hp

def historyEvents {width : Nat} (limit : Word width) (state : State width) :
    List (Edit width × Option (WordHashWordPreparation.Request width)) → List (WordHashWordEraseSites.Event width)
  | [] => []
  | (edit,supply)::rest =>
    stepEvents limit state edit supply ++
    historyEvents limit (WordHashWordPreparation.step limit state edit supply).state rest

def historyWork {width : Nat} (limit : Word width) (state : State width) :
    List (Edit width × Option (WordHashWordPreparation.Request width)) → Nat
  | [] => 0
  | (edit,supply)::rest =>
    (WordHashWordPreparation.step limit state edit supply).work +
    historyWork limit (WordHashWordPreparation.step limit state edit supply).state rest

theorem history_work_length {width : Nat} (limit : Word width) (state : State width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width))) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) :
    historyWork limit state requests≤3776*requests.length+WordHashWordEraseSites.charge (historyEvents limit state requests) ∧
      (historyEvents limit state requests).length≤28*requests.length := by
  induction requests generalizing state contents with
  | nil =>
    change 0≤0 ∧ 0≤0
    exact ⟨by decide,by decide⟩
  | cons input rest ih =>
    rcases input with ⟨edit,supply⟩
    have hc:=WordHashWordPreparation.step_correct limit state edit supply ho contents hv hb
    have hh:=step_work_length limit state edit supply contents ho hv
    have ht:=ih _ _ hc.1 hc.2.1 hc.2.2.1
    dsimp only at hh
    simp only [historyWork,historyEvents,List.length_cons,List.length_append,WordHashWordBatchSites.charge_append]
    exact ⟨by have h:=hh.1;have h':=ht.1;have h'':=hc.2.2.2;omega,
      by have h:=hh.2;have h':=ht.2;have h'':=hc.2.2.2;omega⟩

theorem history_events_coupled {width : Nat} (limit : Word width) (left right : State width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width) × Option (WordHashWordPreparation.Request width)))
    (cl cr : Nat → Option Nat) (hol : Owned limit.val left) (hor : Owned limit.val right)
    (hvl : WordHashResizeMode.Valid (view limit.val left) cl) (hvr : WordHashResizeMode.Valid (view limit.val right) cr)
    (hbl : WordHashCapacity.Budget (view limit.val left)) (hbr : WordHashCapacity.Budget (view limit.val right))
    (hc : WordHashArenaSlots.Aligned limit.val left right)
    (hs : ∀ input∈requests,Supplies (input.2.1.map WordHashWordPreparation.decode) (input.2.2.map WordHashWordPreparation.decode)) :
    (historyEvents limit left (wordLeftInputs requests)).map WordHashWordEraseSites.Event.site=
      (historyEvents limit right (wordRightInputs requests)).map WordHashWordEraseSites.Event.site := by
  induction requests generalizing left right cl cr with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,ls,rs⟩
    have hmatch:=hs _ (List.mem_cons_self)
    have he:=step_events_coupled limit left right edit ls rs cl cr hol hor hvl hvr hbl hbr hc hmatch
    have ha:=WordHashArenaSlotController.word_step_aligned limit left right edit ls rs cl cr hol hor hvl hvr hbl hbr hc hmatch
    have hl:=WordHashWordPreparation.step_correct limit left edit ls hol cl hvl hbl
    have hr:=WordHashWordPreparation.step_correct limit right edit rs hor cr hvr hbr
    have ht:=ih _ _ _ _ hl.1 hr.1 hl.2.1 hr.2.1 hl.2.2.1 hr.2.2.1 ha.2.1
      (by intro item hm;exact hs item (List.mem_cons_of_mem _ hm))
    dsimp only [wordLeftInputs,wordRightInputs] at ht
    simp only [wordLeftInputs,wordRightInputs,List.map,historyEvents,List.map_append]
    rw [he,ht]

theorem initialized_histories {width : Nat} (limit : Word width) (lm rm : Word width → Word width)
    (lh rh : Word width → Fin 4)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width) × Option (WordHashWordPreparation.Request width)))
    (hl : 4≤limit.val) (hw : 14*limit.val+7<2^width)
    (hs : ∀ input∈requests,Supplies (input.2.1.map WordHashWordPreparation.decode) (input.2.2.map WordHashWordPreparation.decode)) :
    ∃ left right,WordHashArenaInitialized.initial limit.val lm lh=some left ∧
      WordHashArenaInitialized.initial limit.val rm rh=some right ∧
      (historyEvents limit left (wordLeftInputs requests)).map WordHashWordEraseSites.Event.site=
        (historyEvents limit right (wordRightInputs requests)).map WordHashWordEraseSites.Event.site ∧
      historyWork limit left (wordLeftInputs requests)≤3776*requests.length+
        WordHashWordEraseSites.charge (historyEvents limit left (wordLeftInputs requests)) ∧
      historyWork limit right (wordRightInputs requests)≤3776*requests.length+
        WordHashWordEraseSites.charge (historyEvents limit right (wordRightInputs requests)) ∧
      (historyEvents limit left (wordLeftInputs requests)).length≤28*requests.length ∧
      (historyEvents limit right (wordRightInputs requests)).length≤28*requests.length := by
  obtain ⟨left,right,li,ri,hc,hol,hor,hvl,hvr,hbl,hbr⟩:=WordHashArenaSlots.initial_aligned limit.val lm rm lh rh hl hw
  have he:=history_events_coupled limit left right requests (fun _=>none) (fun _=>none) hol hor hvl hvr hbl hbr hc hs
  have lc:=history_work_length limit left (wordLeftInputs requests) (fun _=>none) hol hvl hbl
  have rc:=history_work_length limit right (wordRightInputs requests) (fun _=>none) hor hvr hbr
  simp only [wordLeftInputs,wordRightInputs,List.length_map] at lc rc
  exact ⟨left,right,li,ri,he,lc.1,rc.1,lc.2,rc.2⟩

end DynamicLexBFS.WordHashWordControllerSites
