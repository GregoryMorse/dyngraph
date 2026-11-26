module
public import WordHashWordCoreCalls

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordControllerCalls
open WordHashLookupPacket WordHashArenaMode WordHashWordBankCalls
open WordHashResizeMode (Edit)
open WordHashArenaSlotController (wordDrive)

def stepCalls {width : Nat} (limit : Word width) (state : State width) (edit : Edit width)
    (supply : Option (WordHashWordPreparation.Request width)) : List (Call width) :=
  match (WordHashWordPreparation.prepare limit state supply).1 with
  | none => []
  | some prepared => WordHashWordCoreCalls.calls limit.val prepared edit

theorem step_accounting {width : Nat} (limit : Word width) (state : State width) (edit : Edit width)
    (supply : Option (WordHashWordPreparation.Request width)) :
    let out:=WordHashWordPreparation.step limit state edit supply
    charge (stepCalls limit state edit supply)=out.bankWork ∧
      (stepCalls limit state edit supply).length≤2+2*out.transfers := by
  cases hp : (WordHashWordPreparation.prepare limit state supply).1 with
  | none => simp [stepCalls,WordHashWordPreparation.step,hp,charge]
  | some prepared =>
    simpa only [stepCalls,WordHashWordPreparation.step,hp] using
      WordHashWordCoreCalls.bankwork_accounting limit.val prepared edit

theorem step_work_count {width : Nat} (limit : Word width) (state : State width) (edit : Edit width)
    (supply : Option (WordHashWordPreparation.Request width)) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) :
    let out:=WordHashWordPreparation.step limit state edit supply
    out.work≤800+432*out.transfers+charge (stepCalls limit state edit supply) ∧
      (stepCalls limit state edit supply).length≤2+2*out.transfers := by
  have hr:=WordHashWordPreparation.step_refinement limit state edit supply ho contents hv hb
  have hc:=step_accounting limit state edit supply
  dsimp only at hr hc ⊢
  rw [hc.1]
  exact ⟨hr.2.1,hc.2⟩

def historyCalls {width : Nat} (limit : Word width) (state : State width) :
    List (Edit width × Option (WordHashWordPreparation.Request width)) → List (Call width)
  | [] => []
  | (edit,supply)::rest =>
    stepCalls limit state edit supply ++
    historyCalls limit (WordHashWordPreparation.step limit state edit supply).state rest

def historyWork {width : Nat} (limit : Word width) (state : State width) :
    List (Edit width × Option (WordHashWordPreparation.Request width)) → Nat
  | [] => 0
  | (edit,supply)::rest =>
    (WordHashWordPreparation.step limit state edit supply).work +
    historyWork limit (WordHashWordPreparation.step limit state edit supply).state rest

theorem history_prefix {width : Nat} (limit : Word width) (state : State width)
    (prior rest : List (Edit width × Option (WordHashWordPreparation.Request width))) :
    historyCalls limit state (prior++rest)=historyCalls limit state prior ++
      historyCalls limit (wordDrive limit state prior).1 rest ∧
    historyWork limit state (prior++rest)=historyWork limit state prior +
      historyWork limit (wordDrive limit state prior).1 rest := by
  induction prior generalizing state with
  | nil => simp [historyCalls,historyWork,wordDrive]
  | cons input prior ih =>
    rcases input with ⟨edit,supply⟩
    have ht:=ih (WordHashWordPreparation.step limit state edit supply).state
    simp only [List.cons_append,historyCalls,historyWork,wordDrive]
    rw [ht.1,ht.2,List.append_assoc,Nat.add_assoc]
    exact ⟨rfl,rfl⟩

theorem history_work_count {width : Nat} (limit : Word width) (state : State width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width))) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) :
    historyWork limit state requests≤2528*requests.length+charge (historyCalls limit state requests) ∧
      (historyCalls limit state requests).length≤10*requests.length := by
  induction requests generalizing state contents with
  | nil => exact ⟨Nat.le_refl 0,Nat.le_refl 0⟩
  | cons input rest ih =>
    rcases input with ⟨edit,supply⟩
    have hp:=WordHashWordPreparation.step_correct limit state edit supply ho contents hv hb
    have hh:=step_work_count limit state edit supply contents ho hv hb
    have ht:=ih _ _ hp.1 hp.2.1 hp.2.2.1
    dsimp only at hh
    simp only [historyWork,historyCalls,List.length_cons,List.length_append,WordHashWordCoreCalls.charge_append]
    exact ⟨by have h:=hh.1;have h':=ht.1;have h'':=hp.2.2.2;omega,
      by have h:=hh.2;have h':=ht.2;have h'':=hp.2.2.2;omega⟩

theorem initialized_work {width : Nat} (limit : Word width) (memory : Word width → Word width)
    (hash : Word width → Fin 4)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width)))
    (hl : 4≤limit.val) (hw : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory hash=some state ∧
      historyWork limit state requests≤2528*requests.length+charge (historyCalls limit state requests) ∧
      (historyCalls limit state requests).length≤10*requests.length := by
  obtain ⟨state,hi,ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory hash hl hw
  have h:=history_work_count limit state requests (fun _=>none) ho hv hb
  exact ⟨state,hi,h.1,h.2⟩

open WordHashArenaSlotController (Supplies OptionalAligned wordLeftInputs wordRightInputs)
open WordHashWordCallContext (Corresponding corresponding_append)

theorem step_contexts {width : Nat} (limit : Word width) (left right : State width) (edit : Edit width)
    (ls rs : Option (WordHashWordPreparation.Request width)) (cl cr : Nat → Option Nat)
    (hol : Owned limit.val left) (hor : Owned limit.val right)
    (hvl : WordHashResizeMode.Valid (view limit.val left) cl) (hvr : WordHashResizeMode.Valid (view limit.val right) cr)
    (hbl : WordHashCapacity.Budget (view limit.val left)) (hbr : WordHashCapacity.Budget (view limit.val right))
    (hc : WordHashArenaSlots.Aligned limit.val left right)
    (hs : Supplies (ls.map WordHashWordPreparation.decode) (rs.map WordHashWordPreparation.decode)) :
    Corresponding (stepCalls limit left edit ls) (stepCalls limit right edit rs) := by
  have pl:=WordHashWordPreparation.prepare_refinement limit left ls hol cl hvl
  have pr:=WordHashWordPreparation.prepare_refinement limit right rs hor cr hvr
  have hp:=WordHashArenaSlotController.prepare_aligned limit.val left right _ _ hol hor hc hs
  unfold stepCalls
  rw [pl.1,pr.1]
  cases ll : WordHashArenaController.prepare limit.val left (ls.map WordHashWordPreparation.decode) with
  | none =>
    cases rr : WordHashArenaController.prepare limit.val right (rs.map WordHashWordPreparation.decode) with
    | none => exact .nil
    | some prepared => simp only [ll,rr,OptionalAligned] at hp
  | some prepared =>
    cases rr : WordHashArenaController.prepare limit.val right (rs.map WordHashWordPreparation.decode) with
    | none => simp only [ll,rr,OptionalAligned] at hp
    | some other =>
      simp only [ll,rr,OptionalAligned] at hp
      have hl:=WordHashArenaController.prepare_sound limit.val left hol cl hvl hbl _ prepared ll
      have hr:=WordHashArenaController.prepare_sound limit.val right hor cr hvr hbr _ other rr
      exact WordHashWordCoreCalls.contexts limit.val prepared other edit cl cr hl.1 hr.1 hl.2.1 hr.2.1 hp

theorem history_contexts {width : Nat} (limit : Word width) (left right : State width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width) × Option (WordHashWordPreparation.Request width)))
    (cl cr : Nat → Option Nat) (hol : Owned limit.val left) (hor : Owned limit.val right)
    (hvl : WordHashResizeMode.Valid (view limit.val left) cl) (hvr : WordHashResizeMode.Valid (view limit.val right) cr)
    (hbl : WordHashCapacity.Budget (view limit.val left)) (hbr : WordHashCapacity.Budget (view limit.val right))
    (hc : WordHashArenaSlots.Aligned limit.val left right)
    (hs : ∀ input∈requests,Supplies (input.2.1.map WordHashWordPreparation.decode) (input.2.2.map WordHashWordPreparation.decode)) :
    Corresponding (historyCalls limit left (wordLeftInputs requests))
      (historyCalls limit right (wordRightInputs requests)) := by
  induction requests generalizing left right cl cr with
  | nil => exact .nil
  | cons input rest ih =>
    rcases input with ⟨edit,ls,rs⟩
    have hmatch:=hs _ List.mem_cons_self
    have hh:=step_contexts limit left right edit ls rs cl cr hol hor hvl hvr hbl hbr hc hmatch
    have ha:=WordHashArenaSlotController.word_step_aligned limit left right edit ls rs cl cr hol hor hvl hvr hbl hbr hc hmatch
    have hl:=WordHashWordPreparation.step_correct limit left edit ls hol cl hvl hbl
    have hr:=WordHashWordPreparation.step_correct limit right edit rs hor cr hvr hbr
    have ht:=ih _ _ _ _ hl.1 hr.1 hl.2.1 hr.2.1 hl.2.2.1 hr.2.2.1 ha.2.1
      (by intro item hm;exact hs item (List.mem_cons_of_mem _ hm))
    dsimp only [wordLeftInputs,wordRightInputs] at ht
    simp only [wordLeftInputs,wordRightInputs,List.map,historyCalls]
    exact corresponding_append hh ht

theorem initialized_call_contexts {width : Nat} (limit : Word width) (lm rm : Word width → Word width)
    (lh rh : Word width → Fin 4)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width) × Option (WordHashWordPreparation.Request width)))
    (hl : 4≤limit.val) (hw : 14*limit.val+7<2^width)
    (hs : ∀ input∈requests,Supplies (input.2.1.map WordHashWordPreparation.decode) (input.2.2.map WordHashWordPreparation.decode)) :
    ∃ left right,WordHashArenaInitialized.initial limit.val lm lh=some left ∧
      WordHashArenaInitialized.initial limit.val rm rh=some right ∧
      Corresponding (historyCalls limit left (wordLeftInputs requests)) (historyCalls limit right (wordRightInputs requests)) ∧
      historyWork limit left (wordLeftInputs requests)≤2528*requests.length+charge (historyCalls limit left (wordLeftInputs requests)) ∧
      historyWork limit right (wordRightInputs requests)≤2528*requests.length+charge (historyCalls limit right (wordRightInputs requests)) ∧
      (historyCalls limit left (wordLeftInputs requests)).length≤10*requests.length ∧
      (historyCalls limit right (wordRightInputs requests)).length≤10*requests.length := by
  obtain ⟨left,right,li,ri,hc,hol,hor,hvl,hvr,hbl,hbr⟩:=WordHashArenaSlots.initial_aligned limit.val lm rm lh rh hl hw
  have he:=history_contexts limit left right requests (fun _=>none) (fun _=>none) hol hor hvl hvr hbl hbr hc hs
  have lc:=history_work_count limit left (wordLeftInputs requests) (fun _=>none) hol hvl hbl
  have rc:=history_work_count limit right (wordRightInputs requests) (fun _=>none) hor hvr hbr
  simp only [wordLeftInputs,wordRightInputs,List.length_map] at lc rc
  exact ⟨left,right,li,ri,he,lc.1,rc.1,lc.2,rc.2⟩

end DynamicLexBFS.WordHashWordControllerCalls
