module
public import WordHashWordCallEpoch

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordCallEpochHistory
open WordHashLookupPacket WordHashWordBankCalls WordHashArenaEpoch WordHashArenaMode
open WordHashResizeMode (Edit)
open WordHashWordEpochHistory
open WordHashWordControllerCalls
open WordHashWordCallEpoch

abbrev Entry (width : Nat) := Nat × Call width

def label {width : Nat} (names : Names) (calls : List (Call width)) : List (Entry width) :=
  calls.map (fun call=>(names call.lane,call))

def Admitted {width : Nat} (catalog : Catalog width) (entries : List (Entry width)) : Prop :=
  ∀ entry∈entries,catalog entry.1=some ⟨entry.2.cap,entry.2.hash⟩

def Extends {width : Nat} (before after : Catalog width) : Prop :=
  ∀ epoch descriptor,before epoch=some descriptor → after epoch=some descriptor

theorem record_extends {width : Nat} (next : Nat) (creation : Option (Bool × Descriptor width))
    (catalog : Catalog width) (hf : Fresh next catalog) :
    Extends catalog (recordCatalog next creation catalog) := by
  intro epoch descriptor he
  have hb:=existing_before next epoch catalog descriptor hf he
  have hn : epoch≠next:=by omega
  cases creation with
  | none => exact he
  | some value => simp only [recordCatalog,hn,ite_false];exact he

theorem collect_extends {width : Nat} (limit : Word width) (next : Nat) (state : State width)
    (names : Names) (catalog : Catalog width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width))) (hf : Fresh next catalog) :
    Extends catalog (collect limit next state names catalog requests).2 := by
  induction requests generalizing next state names catalog with
  | nil => intro epoch descriptor he;exact he
  | cons input rest ih =>
    rcases input with ⟨edit,supply⟩
    have he:=record_extends next (wordBirth limit state supply) catalog hf
    have hh:=ih (next+1) (WordHashWordPreparation.step limit state edit supply).state
      (recordNames next (wordBirth limit state supply) names) (recordCatalog next (wordBirth limit state supply) catalog)
      (record_fresh next _ catalog hf)
    intro epoch descriptor ha
    exact hh epoch descriptor (he epoch descriptor ha)

def history {width : Nat} (limit : Word width) (next : Nat) (state : State width) (names : Names) :
    List (Edit width × Option (WordHashWordPreparation.Request width)) → List (Entry width)
  | [] => []
  | (edit,supply)::rest =>
    let afterNames:=recordNames next (wordBirth limit state supply) names
    label afterNames (stepCalls limit state edit supply) ++
      history limit (next+1) (WordHashWordPreparation.step limit state edit supply).state afterNames rest

theorem history_projection {width : Nat} (limit : Word width) (next : Nat) (state : State width) (names : Names)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width))) :
    (history limit next state names requests).map Prod.snd=historyCalls limit state requests := by
  induction requests generalizing next state names with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,supply⟩
    simp only [history,historyCalls,List.map_append,label,List.map_map,Function.comp_def]
    rw [ih,List.map_id']

theorem history_admitted {width : Nat} (limit : Word width) (next : Nat) (state : State width)
    (names : Names) (catalog : Catalog width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width)))
    (contents : Nat → Option Nat) (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (ht : Tagged catalog names state) (hf : Fresh next catalog) :
    Admitted (collect limit next state names catalog requests).2 (history limit next state names requests) := by
  induction requests generalizing next state names catalog contents with
  | nil => intro entry he;cases he
  | cons input rest ih =>
    rcases input with ⟨edit,supply⟩
    have hc:=step_calls_tagged limit next state edit supply catalog names contents ho hv ht hf
    have hp:=WordHashWordPreparation.step_correct limit state edit supply ho contents hv hb
    have he:=word_step_tagged limit next state edit supply catalog names contents ho hv hb ht hf
    have hh:=ih (next+1) _ _ _ _ hp.1 hp.2.1 hp.2.2.1 he.1 he.2
    have hx:=collect_extends limit (next+1) (WordHashWordPreparation.step limit state edit supply).state
      (recordNames next (wordBirth limit state supply) names) (recordCatalog next (wordBirth limit state supply) catalog) rest he.2
    intro entry hm
    change entry∈label _ _ ++ history limit (next+1) _ _ rest at hm
    rcases List.mem_append.mp hm with hm|hm
    · rcases List.mem_map.mp hm with ⟨call,hcall,rfl⟩
      exact hx _ _ (hc call hcall)
    · exact hh entry hm

theorem initialized_epoch_calls {width : Nat} (limit : Word width) (memory : Word width → Word width)
    (hash : Word width → Fin 4)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width)))
    (hl : 4≤limit.val) (hw : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory hash=some state ∧
      let calls:=history limit 1 state initialNames requests
      let catalog:=(collect limit 1 state initialNames (initialCatalog hash) requests).2
      calls.map Prod.snd=historyCalls limit state requests ∧ Admitted catalog calls ∧
      (∀ entry∈calls,entry.1<1+requests.length) ∧
      historyWork limit state requests≤2528*requests.length+charge (calls.map Prod.snd) ∧
      calls.length≤10*requests.length := by
  obtain ⟨state,hi,ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory hash hl hw
  have ht:=initial_tagged limit.val memory hash state hi
  have hf:=initial_fresh hash
  have ha:=history_admitted limit 1 state initialNames (initialCatalog hash) requests (fun _=>none) ho hv hb ht hf
  have he:=history_tagged limit 1 state initialNames (initialCatalog hash) requests (fun _=>none) ho hv hb ht hf
  have hp:=history_projection limit 1 state initialNames requests
  have hc:=history_work_count limit state requests (fun _=>none) ho hv hb
  refine ⟨state,hi,hp,ha,?_,?_,?_⟩
  · intro entry hm
    exact existing_before (1+requests.length) entry.1 _ _ he.2 (ha entry hm)
  · rw [hp];exact hc.1
  · have hn:=congrArg List.length hp
    simp only [List.length_map] at hn
    rw [hn];exact hc.2

open WordHashWordCallContext (Related Corresponding)
open WordHashArenaSlotController (Supplies wordLeftInputs wordRightInputs)

inductive Matched {width : Nat} : List (Entry width) → List (Entry width) → Prop where
  | nil : Matched [] []
  | cons {left right : Entry width} {ls rs : List (Entry width)}
      (epoch : left.1=right.1) (inputs : Related left.2 right.2) (tail : Matched ls rs) :
      Matched (left::ls) (right::rs)

theorem label_matched {width : Nat} (names : Names) (left right : List (Call width))
    (hc : Corresponding left right) : Matched (label names left) (label names right) := by
  induction hc with
  | nil => exact .nil
  | cons head tail ih =>
    exact .cons (congrArg names head.1) head ih

theorem matched_append {width : Nat} (ll lr rl rr : List (Entry width))
    (hl : Matched ll rl) (hr : Matched lr rr) : Matched (ll++lr) (rl++rr) := by
  induction hl with
  | nil => exact hr
  | cons epoch inputs tail ih => exact .cons epoch inputs ih

theorem history_matched {width : Nat} (limit : Word width) (next : Nat) (left right : State width)
    (ln rn : Names)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width) × Option (WordHashWordPreparation.Request width)))
    (cl cr : Nat → Option Nat) (hol : Owned limit.val left) (hor : Owned limit.val right)
    (hvl : WordHashResizeMode.Valid (view limit.val left) cl) (hvr : WordHashResizeMode.Valid (view limit.val right) cr)
    (hbl : WordHashCapacity.Budget (view limit.val left)) (hbr : WordHashCapacity.Budget (view limit.val right))
    (hc : WordHashArenaSlots.Aligned limit.val left right) (hn : ln=rn)
    (hs : ∀ input∈requests,Supplies (input.2.1.map WordHashWordPreparation.decode) (input.2.2.map WordHashWordPreparation.decode)) :
    Matched (history limit next left ln (wordLeftInputs requests)) (history limit next right rn (wordRightInputs requests)) := by
  induction requests generalizing next left right ln rn cl cr with
  | nil => exact .nil
  | cons input rest ih =>
    rcases input with ⟨edit,ls,rs⟩
    subst rn
    have hm:=hs _ List.mem_cons_self
    have he:=word_birth_coupled limit left right ls rs cl cr hol hor hvl hvr hc hm
    have hn:=(record_coupled next (wordBirth limit left ls) (wordBirth limit right rs) ln
      (fun _=>none) (fun _=>none) he (by intro epoch;rfl)).1
    have ha:=WordHashArenaSlotController.word_step_aligned limit left right edit ls rs cl cr hol hor hvl hvr hbl hbr hc hm
    have hl:=WordHashWordPreparation.step_correct limit left edit ls hol cl hvl hbl
    have hr:=WordHashWordPreparation.step_correct limit right edit rs hor cr hvr hbr
    have hh:=ih (next+1) _ _ _ _ _ _ hl.1 hr.1 hl.2.1 hr.2.1 hl.2.2.1 hr.2.2.1 ha.2.1 hn
      (by intro item hi;exact hs item (List.mem_cons_of_mem _ hi))
    have hp:=label_matched (recordNames next (wordBirth limit left ls) ln) _ _
      (step_contexts limit left right edit ls rs cl cr hol hor hvl hvr hbl hbr hc hm)
    rw [hn] at hp
    have head : Matched (label (recordNames next (wordBirth limit left ls) ln) (stepCalls limit left edit ls))
        (label (recordNames next (wordBirth limit right rs) ln) (stepCalls limit right edit rs)) := by
      rw [hn];exact hp
    simpa only [wordLeftInputs,wordRightInputs,List.map,history] using matched_append _ _ _ _ head hh

theorem initialized_matched_epochs {width : Nat} (limit : Word width) (lm rm : Word width → Word width)
    (lh rh : Word width → Fin 4)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width) × Option (WordHashWordPreparation.Request width)))
    (hl : 4≤limit.val) (hw : 14*limit.val+7<2^width)
    (hs : ∀ input∈requests,Supplies (input.2.1.map WordHashWordPreparation.decode) (input.2.2.map WordHashWordPreparation.decode)) :
    ∃ left right,WordHashArenaInitialized.initial limit.val lm lh=some left ∧
      WordHashArenaInitialized.initial limit.val rm rh=some right ∧
      Matched (history limit 1 left initialNames (wordLeftInputs requests)) (history limit 1 right initialNames (wordRightInputs requests)) ∧
      Admitted (collect limit 1 left initialNames (initialCatalog lh) (wordLeftInputs requests)).2
        (history limit 1 left initialNames (wordLeftInputs requests)) ∧
      Admitted (collect limit 1 right initialNames (initialCatalog rh) (wordRightInputs requests)).2
        (history limit 1 right initialNames (wordRightInputs requests)) := by
  obtain ⟨left,right,li,ri,hc,hol,hor,hvl,hvr,hbl,hbr⟩:=WordHashArenaSlots.initial_aligned limit.val lm rm lh rh hl hw
  have hm:=history_matched limit 1 left right initialNames initialNames requests (fun _=>none) (fun _=>none)
    hol hor hvl hvr hbl hbr hc rfl hs
  have la:=history_admitted limit 1 left initialNames (initialCatalog lh) (wordLeftInputs requests) (fun _=>none)
    hol hvl hbl (initial_tagged limit.val lm lh left li) (initial_fresh lh)
  have ra:=history_admitted limit 1 right initialNames (initialCatalog rh) (wordRightInputs requests) (fun _=>none)
    hor hvr hbr (initial_tagged limit.val rm rh right ri) (initial_fresh rh)
  exact ⟨left,right,li,ri,hm,la,ra⟩

end DynamicLexBFS.WordHashWordCallEpochHistory
