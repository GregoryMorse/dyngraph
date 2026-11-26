import WordHashWordCoreCalls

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

end DynamicLexBFS.WordHashWordControllerCalls
