module
public import WordHashSeededRequest

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashSeededHistory
open WordHashLookupPacket WordHashArenaMode WordHashArenaEpoch WordHashMultiplyShift
open WordHashWordEpochHistory WordHashWordCallEpochHistory WordHashWordControllerCalls WordHashSeededRequest
open WordHashResizeMode (Edit)
open WordHashArenaSlotController (wordLeftInputs wordRightInputs Supplies)

theorem prepare_birth_property {width : Nat} (limit : Nat) (state : State width) (supply : Option (Descriptor width))
    (property : Descriptor width → Prop) (ho : Owned limit state) (hf : Supplied property supply) :
    Created property (prepareBirth limit state supply) := by
  have hown:=normalize_owned limit state ho
  unfold prepareBirth WordHashArenaController.prepare
  dsimp only
  generalize he : normalize state=current at hown ⊢
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | active oc nc oh nh os ns => exact True.intro
  | single cap hash slot =>
    let s : State width:=⟨arena,.single cap hash slot,head,count,otherHead,otherCount⟩
    cases ht : WordHashLazySchedule.target count.val cap with
    | none => simp only [ht,birth,ite_true,Created]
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
            dsimp only [s] at hb
            rw [hb]
            exact hf
        · simp only [hdest,ite_false,birth,Created]

theorem prepare_birth_family {width : Nat} (limit : Nat) (state : State width) (supply : Option (Descriptor width))
    (ho : Owned limit state) (hf : SupplyFamily supply) : CreationFamily (prepareBirth limit state supply) :=
  prepare_birth_property limit state supply Family ho hf

theorem word_birth_family {width : Nat} (limit : Word width) (state : State width)
    (supply : Option (WordHashWordPreparation.Request width)) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hf : SupplyFamily (supply.map WordHashWordPreparation.decode)) : CreationFamily (wordBirth limit state supply) := by
  rw [word_birth_refinement limit state supply contents ho hv]
  exact prepare_birth_family limit.val state _ ho hf

theorem history_catalog_family {width : Nat} (limit : Word width) (next : Nat) (state : State width)
    (names : Names) (catalog : Catalog width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width))) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (hc : CatalogFamily catalog)
    (hf : ∀ input∈requests,SupplyFamily (input.2.map WordHashWordPreparation.decode)) :
    CatalogFamily (collect limit next state names catalog requests).2 := by
  induction requests generalizing next state names catalog contents with
  | nil => exact hc
  | cons input rest ih =>
    rcases input with ⟨edit,supply⟩
    have hnew:=record_family next (wordBirth limit state supply) catalog hc
      (word_birth_family limit state supply contents ho hv (hf _ List.mem_cons_self))
    have hp:=WordHashWordPreparation.step_correct limit state edit supply ho contents hv hb
    exact ih (next+1) _ _ _ _ hp.1 hp.2.1 hp.2.2.1 hnew
      (by intro item hi;exact hf item (List.mem_cons_of_mem _ hi))

theorem history_call_family {width : Nat} (limit : Word width) (next : Nat) (state : State width)
    (names : Names) (catalog : Catalog width)
    (requests : List (Edit width × Option (WordHashWordPreparation.Request width))) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (ht : Tagged catalog names state)
    (hf : Fresh next catalog) (hc : CatalogFamily catalog)
    (hs : ∀ input∈requests,SupplyFamily (input.2.map WordHashWordPreparation.decode)) :
    ∀ call∈historyCalls limit state requests,Family ⟨call.cap,call.hash⟩ := by
  have hcat:=history_catalog_family limit next state names catalog requests contents ho hv hb hc hs
  have hadm:=history_admitted limit next state names catalog requests contents ho hv hb ht hf
  have hproj:=history_projection limit next state names requests
  intro call hm
  rw [←hproj] at hm
  rcases List.mem_map.mp hm with ⟨entry,hentry,rfl⟩
  exact hcat entry.1 ⟨entry.2.cap,entry.2.hash⟩ (hadm entry hentry)

theorem initialized_family_calls {width : Nat} (limit : Word width) (memory : Word width → Word width)
    (seed : Seed width) (inputs : List (WordHashSeededRequest.Input width))
    (hl : 4≤limit.val) (hw : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory (initialHash seed)=some state ∧
      CatalogFamily (collect limit 1 state initialNames (initialCatalog (initialHash seed)) (encode inputs)).2 ∧
      (∀ call∈historyCalls limit state (encode inputs),Family ⟨call.cap,call.hash⟩) ∧
      historyWork limit state (encode inputs)≤2528*inputs.length+WordHashWordBankCalls.charge (historyCalls limit state (encode inputs)) ∧
      (historyCalls limit state (encode inputs)).length≤10*inputs.length := by
  obtain ⟨state,hi,ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory (initialHash seed) hl hw
  have hwidth:=arena_width limit hl hw
  have hc:=initial_catalog_family seed hwidth
  have ht:=initial_tagged limit.val memory (initialHash seed) state hi
  have hf:=initial_fresh (initialHash seed)
  have hs:=encoded_family inputs
  have hcat:=history_catalog_family limit 1 state initialNames (initialCatalog (initialHash seed)) (encode inputs) (fun _=>none) ho hv hb hc hs
  have hcalls:=history_call_family limit 1 state initialNames (initialCatalog (initialHash seed)) (encode inputs) (fun _=>none) ho hv hb ht hf hc hs
  have hcost:=history_work_count limit state (encode inputs) (fun _=>none) ho hv hb
  simp only [WordHashSeededRequest.encode,List.length_map] at hcost
  exact ⟨state,hi,hcat,hcalls,hcost.1,hcost.2⟩

abbrev PairedInput (width : Nat) := Edit width × Nat × Seed width × Seed width

def pairedEncode {width : Nat} (inputs : List (PairedInput width)) :=
  inputs.map (fun input=>(input.1,make input.2.1 input.2.2.1,make input.2.1 input.2.2.2))

theorem paired_supplies {width : Nat} (inputs : List (PairedInput width)) :
    ∀ input∈pairedEncode inputs,Supplies (input.2.1.map WordHashWordPreparation.decode) (input.2.2.map WordHashWordPreparation.decode) := by
  intro input hi
  rcases List.mem_map.mp hi with ⟨original,ho,rfl⟩
  exact make_supplies original.2.1 original.2.2.1 original.2.2.2

theorem paired_families {width : Nat} (inputs : List (PairedInput width)) :
    (∀ input∈wordLeftInputs (pairedEncode inputs),SupplyFamily (input.2.map WordHashWordPreparation.decode)) ∧
    (∀ input∈wordRightInputs (pairedEncode inputs),SupplyFamily (input.2.map WordHashWordPreparation.decode)) := by
  constructor
  · intro input hi
    rcases List.mem_map.mp hi with ⟨pair,hp,rfl⟩
    rcases List.mem_map.mp hp with ⟨original,ho,rfl⟩
    exact make_family original.2.1 original.2.2.1
  · intro input hi
    rcases List.mem_map.mp hi with ⟨pair,hp,rfl⟩
    rcases List.mem_map.mp hp with ⟨original,ho,rfl⟩
    exact make_family original.2.1 original.2.2.2

theorem initialized_paired_family_calls {width : Nat} (limit : Word width) (lm rm : Word width → Word width)
    (ls rs : Seed width) (inputs : List (PairedInput width)) (hl : 4≤limit.val) (hw : 14*limit.val+7<2^width) :
    ∃ left right,WordHashArenaInitialized.initial limit.val lm (initialHash ls)=some left ∧
      WordHashArenaInitialized.initial limit.val rm (initialHash rs)=some right ∧
      let requests:=pairedEncode inputs
      Matched (history limit 1 left initialNames (wordLeftInputs requests)) (history limit 1 right initialNames (wordRightInputs requests)) ∧
      (∀ call∈historyCalls limit left (wordLeftInputs requests),Family ⟨call.cap,call.hash⟩) ∧
      (∀ call∈historyCalls limit right (wordRightInputs requests),Family ⟨call.cap,call.hash⟩) ∧
      historyWork limit left (wordLeftInputs requests)≤2528*inputs.length+WordHashWordBankCalls.charge (historyCalls limit left (wordLeftInputs requests)) ∧
      historyWork limit right (wordRightInputs requests)≤2528*inputs.length+WordHashWordBankCalls.charge (historyCalls limit right (wordRightInputs requests)) ∧
      (historyCalls limit left (wordLeftInputs requests)).length≤10*inputs.length ∧
      (historyCalls limit right (wordRightInputs requests)).length≤10*inputs.length := by
  obtain ⟨left,right,li,ri,hc,hol,hor,hvl,hvr,hbl,hbr⟩:=WordHashArenaSlots.initial_aligned limit.val lm rm (initialHash ls) (initialHash rs) hl hw
  have hwidth:=arena_width limit hl hw
  have hs:=paired_supplies inputs
  have hf:=paired_families inputs
  have hm:=history_matched limit 1 left right initialNames initialNames (pairedEncode inputs) (fun _=>none) (fun _=>none)
    hol hor hvl hvr hbl hbr hc rfl hs
  have lf:=history_call_family limit 1 left initialNames (initialCatalog (initialHash ls)) (wordLeftInputs (pairedEncode inputs))
    (fun _=>none) hol hvl hbl (initial_tagged limit.val lm (initialHash ls) left li) (initial_fresh (initialHash ls))
    (initial_catalog_family ls hwidth) hf.1
  have rf:=history_call_family limit 1 right initialNames (initialCatalog (initialHash rs)) (wordRightInputs (pairedEncode inputs))
    (fun _=>none) hor hvr hbr (initial_tagged limit.val rm (initialHash rs) right ri) (initial_fresh (initialHash rs))
    (initial_catalog_family rs hwidth) hf.2
  have lcost:=history_work_count limit left (wordLeftInputs (pairedEncode inputs)) (fun _=>none) hol hvl hbl
  have rcost:=history_work_count limit right (wordRightInputs (pairedEncode inputs)) (fun _=>none) hor hvr hbr
  simp only [wordLeftInputs,wordRightInputs,pairedEncode,List.length_map] at lcost rcost
  exact ⟨left,right,li,ri,hm,lf,rf,lcost.1,rcost.1,lcost.2,rcost.2⟩

theorem word_birth_matches {width : Nat} (limit : Word width) (state : State width) (bits : Nat) (seed : Seed width)
    (contents : Nat → Option Nat) (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents) :
    Created (Matches (bits,seed)) (wordBirth limit state (make bits seed)) := by
  rw [word_birth_refinement limit state (make bits seed) contents ho hv]
  exact prepare_birth_property limit.val state _ (Matches (bits,seed)) ho (make_matches bits seed)

def collectSpecs {width : Nat} (limit : Word width) (next : Nat) (state : State width) (specs : SeedCatalog width) :
    List (WordHashSeededRequest.Input width) → SeedCatalog width
  | [] => specs
  | (edit,bits,seed)::rest =>
    let supply:=make bits seed
    let creation:=wordBirth limit state supply
    collectSpecs limit (next+1) (WordHashWordPreparation.step limit state edit supply).state
      (recordSpecs next creation (bits,seed) specs) rest

theorem history_seed_bindings {width : Nat} (limit : Word width) (next : Nat) (state : State width)
    (names : Names) (catalog : Catalog width) (specs : SeedCatalog width)
    (inputs : List (WordHashSeededRequest.Input width)) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (hc : BoundCatalog catalog specs) :
    BoundCatalog (collect limit next state names catalog (WordHashSeededRequest.encode inputs)).2
      (collectSpecs limit next state specs inputs) := by
  induction inputs generalizing next state names catalog specs contents with
  | nil => exact hc
  | cons input rest ih =>
    rcases input with ⟨edit,bits,seed⟩
    have hnew:=record_bindings next (wordBirth limit state (make bits seed)) (bits,seed) catalog specs hc
      (word_birth_matches limit state bits seed contents ho hv)
    have hp:=WordHashWordPreparation.step_correct limit state edit (make bits seed) ho contents hv hb
    exact ih (next+1) _ _ _ _ _ hp.1 hp.2.1 hp.2.2.1 hnew

theorem initialized_seed_bindings {width : Nat} (limit : Word width) (memory : Word width → Word width)
    (seed : Seed width) (inputs : List (WordHashSeededRequest.Input width))
    (hl : 4≤limit.val) (hw : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory (initialHash seed)=some state ∧
      let specs:=collectSpecs limit 1 state (initialSpecs seed) inputs
      let catalog:=(collect limit 1 state initialNames (initialCatalog (initialHash seed)) (WordHashSeededRequest.encode inputs)).2
      CatalogFamily catalog ∧ BoundCatalog catalog specs ∧
      (∀ entry∈history limit 1 state initialNames (WordHashSeededRequest.encode inputs),
        ∃ spec,specs entry.1=some spec ∧ Matches spec ⟨entry.2.cap,entry.2.hash⟩) ∧
      historyWork limit state (WordHashSeededRequest.encode inputs)≤2528*inputs.length+
        WordHashWordBankCalls.charge (historyCalls limit state (WordHashSeededRequest.encode inputs)) ∧
      (historyCalls limit state (WordHashSeededRequest.encode inputs)).length≤10*inputs.length := by
  obtain ⟨state,hi,ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory (initialHash seed) hl hw
  have hwidth:=arena_width limit hl hw
  have hc:=history_seed_bindings limit 1 state initialNames (initialCatalog (initialHash seed)) (initialSpecs seed)
    inputs (fun _=>none) ho hv hb (initial_bindings seed hwidth)
  have ha:=history_admitted limit 1 state initialNames (initialCatalog (initialHash seed)) (WordHashSeededRequest.encode inputs)
    (fun _=>none) ho hv hb (initial_tagged limit.val memory (initialHash seed) state hi) (initial_fresh (initialHash seed))
  have hcat:=history_catalog_family limit 1 state initialNames (initialCatalog (initialHash seed)) (WordHashSeededRequest.encode inputs)
    (fun _=>none) ho hv hb (initial_catalog_family seed hwidth) (encoded_family inputs)
  have hcost:=history_work_count limit state (WordHashSeededRequest.encode inputs) (fun _=>none) ho hv hb
  simp only [WordHashSeededRequest.encode,List.length_map] at hcost
  refine ⟨state,hi,hcat,hc,?_,hcost.1,hcost.2⟩
  intro entry hm
  exact hc entry.1 ⟨entry.2.cap,entry.2.hash⟩ (ha entry hm)

def leftRaw {width : Nat} (inputs : List (PairedInput width)) : List (WordHashSeededRequest.Input width) :=
  inputs.map (fun input=>(input.1,input.2.1,input.2.2.1))

def rightRaw {width : Nat} (inputs : List (PairedInput width)) : List (WordHashSeededRequest.Input width) :=
  inputs.map (fun input=>(input.1,input.2.1,input.2.2.2))

theorem paired_encodings {width : Nat} (inputs : List (PairedInput width)) :
    WordHashSeededRequest.encode (leftRaw inputs)=wordLeftInputs (pairedEncode inputs) ∧
    WordHashSeededRequest.encode (rightRaw inputs)=wordRightInputs (pairedEncode inputs) := by
  simp only [WordHashSeededRequest.encode,leftRaw,rightRaw,wordLeftInputs,wordRightInputs,pairedEncode,List.map_map,Function.comp_def]
  exact ⟨True.intro,True.intro⟩

theorem initialized_paired_seed_bindings {width : Nat} (limit : Word width) (lm rm : Word width → Word width)
    (ls rs : Seed width) (inputs : List (PairedInput width)) (hl : 4≤limit.val) (hw : 14*limit.val+7<2^width) :
    ∃ left right,WordHashArenaInitialized.initial limit.val lm (initialHash ls)=some left ∧
      WordHashArenaInitialized.initial limit.val rm (initialHash rs)=some right ∧
      let requests:=pairedEncode inputs
      Matched (history limit 1 left initialNames (wordLeftInputs requests)) (history limit 1 right initialNames (wordRightInputs requests)) ∧
      (∀ entry∈history limit 1 left initialNames (wordLeftInputs requests),∃ spec,
        collectSpecs limit 1 left (initialSpecs ls) (leftRaw inputs) entry.1=some spec ∧ Matches spec ⟨entry.2.cap,entry.2.hash⟩) ∧
      (∀ entry∈history limit 1 right initialNames (wordRightInputs requests),∃ spec,
        collectSpecs limit 1 right (initialSpecs rs) (rightRaw inputs) entry.1=some spec ∧ Matches spec ⟨entry.2.cap,entry.2.hash⟩) ∧
      historyWork limit left (wordLeftInputs requests)≤2528*inputs.length+WordHashWordBankCalls.charge (historyCalls limit left (wordLeftInputs requests)) ∧
      historyWork limit right (wordRightInputs requests)≤2528*inputs.length+WordHashWordBankCalls.charge (historyCalls limit right (wordRightInputs requests)) ∧
      (historyCalls limit left (wordLeftInputs requests)).length≤10*inputs.length ∧
      (historyCalls limit right (wordRightInputs requests)).length≤10*inputs.length := by
  obtain ⟨left,right,li,ri,hc,hol,hor,hvl,hvr,hbl,hbr⟩:=WordHashArenaSlots.initial_aligned limit.val lm rm (initialHash ls) (initialHash rs) hl hw
  have hwidth:=arena_width limit hl hw
  have hm:=history_matched limit 1 left right initialNames initialNames (pairedEncode inputs) (fun _=>none) (fun _=>none)
    hol hor hvl hvr hbl hbr hc rfl (paired_supplies inputs)
  have lb:=history_seed_bindings limit 1 left initialNames (initialCatalog (initialHash ls)) (initialSpecs ls) (leftRaw inputs)
    (fun _=>none) hol hvl hbl (initial_bindings ls hwidth)
  have rb:=history_seed_bindings limit 1 right initialNames (initialCatalog (initialHash rs)) (initialSpecs rs) (rightRaw inputs)
    (fun _=>none) hor hvr hbr (initial_bindings rs hwidth)
  rw [(paired_encodings inputs).1] at lb
  rw [(paired_encodings inputs).2] at rb
  have la:=history_admitted limit 1 left initialNames (initialCatalog (initialHash ls)) (wordLeftInputs (pairedEncode inputs))
    (fun _=>none) hol hvl hbl (initial_tagged limit.val lm (initialHash ls) left li) (initial_fresh (initialHash ls))
  have ra:=history_admitted limit 1 right initialNames (initialCatalog (initialHash rs)) (wordRightInputs (pairedEncode inputs))
    (fun _=>none) hor hvr hbr (initial_tagged limit.val rm (initialHash rs) right ri) (initial_fresh (initialHash rs))
  have lcost:=history_work_count limit left (wordLeftInputs (pairedEncode inputs)) (fun _=>none) hol hvl hbl
  have rcost:=history_work_count limit right (wordRightInputs (pairedEncode inputs)) (fun _=>none) hor hvr hbr
  simp only [wordLeftInputs,wordRightInputs,pairedEncode,List.length_map] at lcost rcost
  refine ⟨left,right,li,ri,hm,?_,?_,lcost.1,rcost.1,lcost.2,rcost.2⟩
  · intro entry he
    exact lb entry.1 ⟨entry.2.cap,entry.2.hash⟩ (la entry he)
  · intro entry he
    exact rb entry.1 ⟨entry.2.cap,entry.2.hash⟩ (ra entry he)

end DynamicLexBFS.WordHashSeededHistory
