module
public import WordHashArenaEpoch

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordEpochHistory
open WordHashLookupPacket WordHashArenaMode WordHashArenaEpoch
open WordHashResizeMode (Edit)
open WordHashArenaSlotController (Supplies wordLeftInputs wordRightInputs wordDrive)

theorem core_tagged {width : Nat} (limit : Nat) (state : State width) (edit : Edit width)
    (catalog : Catalog width) (names : Names) (ht : Tagged catalog names state) :
    Tagged catalog names (WordHashArenaCore.core limit state edit).2.1 := by
  have hn:=normalize_tagged catalog names state ht
  unfold WordHashArenaCore.core
  dsimp only
  generalize he : normalize state=current at hn ⊢
  cases hl : current.layout with
  | single cap hash slot =>
    cases edit with
    | put key value =>
      simp only []
      split
      · exact hn
      · exact same_layout_tagged catalog names current _ hn rfl
    | erase key => exact same_layout_tagged catalog names current _ hn rfl
  | active oc nc oh nh os ns =>
    cases edit with
    | put key value =>
      apply normalize_tagged
      exact same_layout_tagged catalog names current _ hn rfl
    | erase key =>
      apply normalize_tagged
      exact same_layout_tagged catalog names current _ hn rfl

theorem raw_step_tagged {width : Nat} (limit next : Nat) (state : State width) (edit : Edit width)
    (supply : Option (Descriptor width)) (catalog : Catalog width) (names : Names)
    (ho : Owned limit state) (ht : Tagged catalog names state) (hf : Fresh next catalog) :
    Tagged (recordCatalog next (prepareBirth limit state supply) catalog) (recordNames next (prepareBirth limit state supply) names)
      (WordHashArenaController.step limit state edit supply).2.1 := by
  have hp:=prepare_tagged limit next state supply catalog names ho ht hf
  unfold WordHashArenaController.step
  cases hs : WordHashArenaController.prepare limit state supply with
  | none =>
    simp only [prepareBirth,hs,birth,recordCatalog,recordNames]
    exact ht
  | some prepared =>
    simp only [hs,OptionalTagged] at hp
    exact core_tagged limit prepared edit _ _ hp

def wordBirth {width : Nat} (limit : Word width) (state : State width) (supply : Option (WordHashWordPreparation.Request width)) :=
  birth (WordHashWordArenaCore.normalize state).1 (WordHashWordPreparation.prepare limit state supply).1

theorem word_birth_refinement {width : Nat} (limit : Word width) (state : State width)
    (supply : Option (WordHashWordPreparation.Request width)) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents) :
    wordBirth limit state supply=prepareBirth limit.val state (supply.map WordHashWordPreparation.decode) := by
  unfold wordBirth prepareBirth
  rw [(WordHashWordArenaCore.normalize_refinement state).1,
    (WordHashWordPreparation.prepare_refinement limit state supply ho contents hv).1]

theorem word_step_tagged {width : Nat} (limit : Word width) (next : Nat) (state : State width) (edit : Edit width)
    (supply : Option (WordHashWordPreparation.Request width)) (catalog : Catalog width) (names : Names)
    (contents : Nat → Option Nat) (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (ht : Tagged catalog names state) (hf : Fresh next catalog) :
    Tagged (recordCatalog next (wordBirth limit state supply) catalog) (recordNames next (wordBirth limit state supply) names)
      (WordHashWordPreparation.step limit state edit supply).state ∧
      Fresh (next+1) (recordCatalog next (wordBirth limit state supply) catalog) := by
  have he:=congrArg (fun out=>out.2.1) (WordHashWordPreparation.step_refinement limit state edit supply ho contents hv hb).1
  dsimp only at he
  refine ⟨?_,record_fresh next _ catalog hf⟩
  rw [he,word_birth_refinement limit state supply contents ho hv]
  exact raw_step_tagged limit.val next state edit _ catalog names ho ht hf

def collect {width : Nat} (limit : Word width) (next : Nat) (state : State width) (names : Names) (catalog : Catalog width) :
    List (Edit width × Option (WordHashWordPreparation.Request width)) → Names × Catalog width
  | [] => (names,catalog)
  | (edit,supply)::rest =>
    let created:=wordBirth limit state supply
    collect limit (next+1) (WordHashWordPreparation.step limit state edit supply).state
      (recordNames next created names) (recordCatalog next created catalog) rest

theorem history_tagged {width : Nat} (limit : Word width) (next : Nat) (state : State width) (names : Names) (catalog : Catalog width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width))) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents) (hb : WordHashCapacity.Budget (view limit.val state))
    (ht : Tagged catalog names state) (hf : Fresh next catalog) :
    Tagged (collect limit next state names catalog requests).2 (collect limit next state names catalog requests).1
      (wordDrive limit state requests).1 ∧ Fresh (next+requests.length) (collect limit next state names catalog requests).2 := by
  induction requests generalizing next state names catalog contents with
  | nil => exact ⟨ht,hf⟩
  | cons input rest ih =>
    rcases input with ⟨edit,supply⟩
    have hc:=WordHashWordPreparation.step_correct limit state edit supply ho contents hv hb
    have he:=word_step_tagged limit next state edit supply catalog names contents ho hv hb ht hf
    have hh:=ih (next+1) _ _ _ _ hc.1 hc.2.1 hc.2.2.1 he.1 he.2
    simp only [collect,wordDrive,List.length_cons]
    have hn : next+(rest.length+1)=(next+1)+rest.length:=by omega
    rw [hn]
    exact hh

theorem word_birth_coupled {width : Nat} (limit : Word width) (left right : State width)
    (ls rs : Option (WordHashWordPreparation.Request width)) (cl cr : Nat → Option Nat)
    (hol : Owned limit.val left) (hor : Owned limit.val right)
    (hvl : WordHashResizeMode.Valid (view limit.val left) cl) (hvr : WordHashResizeMode.Valid (view limit.val right) cr)
    (hc : WordHashArenaSlots.Aligned limit.val left right)
    (hs : Supplies (ls.map WordHashWordPreparation.decode) (rs.map WordHashWordPreparation.decode)) :
    metadata (wordBirth limit left ls)=metadata (wordBirth limit right rs) := by
  rw [word_birth_refinement limit left ls cl hol hvl,word_birth_refinement limit right rs cr hor hvr]
  unfold prepareBirth
  exact birth_metadata_coupled limit.val _ _ _ _ (WordHashArenaSlots.normalize_aligned limit.val left right hc)
    (WordHashArenaSlotController.prepare_aligned limit.val left right _ _ hol hor hc hs)

theorem history_coupled {width : Nat} (limit : Word width) (next : Nat) (left right : State width)
    (ln rn : Names) (lc rc : Catalog width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width) × Option (WordHashWordPreparation.Request width)))
    (cl cr : Nat → Option Nat) (hol : Owned limit.val left) (hor : Owned limit.val right)
    (hvl : WordHashResizeMode.Valid (view limit.val left) cl) (hvr : WordHashResizeMode.Valid (view limit.val right) cr)
    (hbl : WordHashCapacity.Budget (view limit.val left)) (hbr : WordHashCapacity.Budget (view limit.val right))
    (hc : WordHashArenaSlots.Aligned limit.val left right) (hn : ln=rn) (hcat : CapsAligned lc rc)
    (hs : ∀ input∈requests,Supplies (input.2.1.map WordHashWordPreparation.decode) (input.2.2.map WordHashWordPreparation.decode)) :
    (collect limit next left ln lc (wordLeftInputs requests)).1=(collect limit next right rn rc (wordRightInputs requests)).1 ∧
      CapsAligned (collect limit next left ln lc (wordLeftInputs requests)).2 (collect limit next right rn rc (wordRightInputs requests)).2 := by
  induction requests generalizing next left right ln rn lc rc cl cr with
  | nil => exact ⟨hn,hcat⟩
  | cons input rest ih =>
    rcases input with ⟨edit,ls,rs⟩
    subst rn
    have hm:=hs _ (List.mem_cons_self)
    have he:=word_birth_coupled limit left right ls rs cl cr hol hor hvl hvr hc hm
    have hr:=record_coupled next (wordBirth limit left ls) (wordBirth limit right rs) ln lc rc he hcat
    have ha:=WordHashArenaSlotController.word_step_aligned limit left right edit ls rs cl cr hol hor hvl hvr hbl hbr hc hm
    have hl:=WordHashWordPreparation.step_correct limit left edit ls hol cl hvl hbl
    have hp:=WordHashWordPreparation.step_correct limit right edit rs hor cr hvr hbr
    have hh:=ih (next+1) _ _ _ _ _ _ _ _ hl.1 hp.1 hl.2.1 hp.2.1 hl.2.2.1 hp.2.2.1 ha.2.1 hr.1 hr.2
      (by intro item hi;exact hs item (List.mem_cons_of_mem _ hi))
    dsimp only [wordLeftInputs,wordRightInputs] at hh
    simpa only [wordLeftInputs,wordRightInputs,List.map,collect] using hh

def initialCatalog {width : Nat} (hash : Word width → Fin 4) : Catalog width :=
  fun epoch=>if epoch=0 then some ⟨4,hash⟩ else none

def initialNames : Names := fun _=>0

theorem initial_tagged {width : Nat} (limit : Nat) (memory : Word width → Word width) (hash : Word width → Fin 4) (state : State width)
    (hi : WordHashArenaInitialized.initial limit memory hash=some state) : Tagged (initialCatalog hash) initialNames state := by
  unfold WordHashArenaInitialized.initial at hi
  cases hr : WordHashArena.reserve limit 4 (WordHashArenaInitialized.blank memory) with
  | none => rw [hr] at hi;cases hi
  | some value =>
    rcases value with ⟨arena,slot⟩
    rw [hr] at hi
    have he:=Option.some.inj hi
    rw [←he]
    rfl

theorem initial_fresh {width : Nat} (hash : Word width → Fin 4) : Fresh 1 (initialCatalog hash) := by
  intro epoch he
  have hn : epoch≠0:=by omega
  simp only [initialCatalog,hn,ite_false]

theorem initialized_epochs {width : Nat} (limit : Word width) (lm rm : Word width → Word width) (lh rh : Word width → Fin 4)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width) × Option (WordHashWordPreparation.Request width)))
    (hl : 4≤limit.val) (hw : 14*limit.val+7<2^width)
    (hs : ∀ input∈requests,Supplies (input.2.1.map WordHashWordPreparation.decode) (input.2.2.map WordHashWordPreparation.decode)) :
    ∃ left right,WordHashArenaInitialized.initial limit.val lm lh=some left ∧ WordHashArenaInitialized.initial limit.val rm rh=some right ∧
      let lo:=collect limit 1 left initialNames (initialCatalog lh) (wordLeftInputs requests)
      let ro:=collect limit 1 right initialNames (initialCatalog rh) (wordRightInputs requests)
      Tagged lo.2 lo.1 (wordDrive limit left (wordLeftInputs requests)).1 ∧ Fresh (1+requests.length) lo.2 ∧
      Tagged ro.2 ro.1 (wordDrive limit right (wordRightInputs requests)).1 ∧ Fresh (1+requests.length) ro.2 ∧
      lo.1=ro.1 ∧ CapsAligned lo.2 ro.2 := by
  obtain ⟨left,right,li,ri,hc,hol,hor,hvl,hvr,hbl,hbr⟩:=WordHashArenaSlots.initial_aligned limit.val lm rm lh rh hl hw
  have lt:=initial_tagged limit.val lm lh left li
  have rt:=initial_tagged limit.val rm rh right ri
  have lc:=history_tagged limit 1 left initialNames (initialCatalog lh) (wordLeftInputs requests) (fun _=>none) hol hvl hbl lt (initial_fresh lh)
  have rc:=history_tagged limit 1 right initialNames (initialCatalog rh) (wordRightInputs requests) (fun _=>none) hor hvr hbr rt (initial_fresh rh)
  have hcaps : CapsAligned (initialCatalog lh) (initialCatalog rh) :=by intro epoch;simp [initialCatalog]
  have hh:=history_coupled limit 1 left right initialNames initialNames (initialCatalog lh) (initialCatalog rh) requests
    (fun _=>none) (fun _=>none) hol hor hvl hvr hbl hbr hc rfl hcaps hs
  simp only [wordLeftInputs,wordRightInputs,List.length_map] at lc rc
  exact ⟨left,right,li,ri,lc.1,lc.2,rc.1,rc.2,hh.1,hh.2⟩

end DynamicLexBFS.WordHashWordEpochHistory
