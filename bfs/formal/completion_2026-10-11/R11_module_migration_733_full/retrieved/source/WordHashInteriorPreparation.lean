module
public import WordHashInteriorProducer

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorPreparation
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)
open WordHashFlatCaller (Store)
open WordHashWordProgram (Context)

def frame {width : Nat} (state : StackState width) : Frame width :=
  (WordHashFlatCaller.decode state.store).active.frame

inductive Instruction where
  | twice | minimum | half
  | destination | requested | limit
  | firstRequested | firstExisting | secondRequested | secondExisting
  | firstLane | secondLane

def execute {width : Nat} (destination requested limit : Word width) : Instruction → StackState width → StackState width
  | .twice,state => {state with store:=WordHashFlatCaller.write state.store (.argument .start) (word width ((word width 2).val*(state.store.registers (.frame .current .oldCapacity)).val))}
  | .minimum,state => {state with store:=WordHashFlatCaller.write state.store (.argument .start) (word width 4)}
  | .half,state => {state with store:=WordHashFlatCaller.write state.store (.argument .start) (word width ((state.store.registers (.frame .current .oldCapacity)).val/2))}
  | .destination,state => {state with store:=WordHashFlatCaller.write state.store (.argument .start) destination}
  | .requested,state => {state with store:=WordHashFlatCaller.write state.store (.argument .capacity) requested}
  | .limit,state => {state with store:=WordHashFlatCaller.write state.store (.parameter .bits) limit}
  | .firstRequested,state => {state with store:=WordHashFlatCaller.write state.store (.argument .initialized) (state.store.registers (.argument .capacity))}
  | .firstExisting,state => {state with store:=WordHashFlatCaller.write state.store (.argument .initialized) (state.store.registers (.frame .current .firstReserved))}
  | .secondRequested,state => {state with store:=WordHashFlatCaller.write state.store (.argument .live) (state.store.registers (.argument .capacity))}
  | .secondExisting,state => {state with store:=WordHashFlatCaller.write state.store (.argument .live) (state.store.registers (.frame .current .secondReserved))}
  | .firstLane,state => {state with store:=WordHashFlatCaller.write state.store (.parameter .salt) (flag width false)}
  | .secondLane,state => {state with store:=WordHashFlatCaller.write state.store (.parameter .salt) (flag width true)}

def primitive {width : Nat} (instruction : Instruction) (state : StackState width) :=
  execute (word width 0) (word width 0) (word width 0) instruction state

theorem execute_frame {width : Nat} (destination requested limit : Word width) (instruction : Instruction) (state : StackState width) :
    frame (execute destination requested limit instruction state)=frame state := by cases instruction <;> rfl

theorem execute_words {width : Nat} (destination requested limit : Word width) (instruction : Instruction) (state : StackState width) :
    (execute destination requested limit instruction state).words=state.words := by cases instruction <;> rfl

theorem execute_heap {width : Nat} (destination requested limit : Word width) (instruction : Instruction) (state : StackState width) :
    (execute destination requested limit instruction state).store.heap=state.store.heap := by cases instruction <;> rfl

attribute [local simp] execute_frame execute_words execute_heap

inductive Test where
  | full | smallDouble | low | dense | same | positive | exceeds | firstFree | secondFree

def test {width : Nat} (state : StackState width) : Test → Bool
  | .full => decide ((state.store.registers (.frame .current .count)).val=(state.store.registers (.frame .current .oldCapacity)).val)
  | .smallDouble => decide ((state.store.registers (.argument .start)).val<(word width 4).val)
  | .low => decide ((state.store.registers (.frame .current .oldCapacity)).val<(word width 8).val)
  | .dense => decide ((state.store.registers (.frame .current .oldCapacity)).val<
      (word width ((word width 4).val*(state.store.registers (.frame .current .count)).val)).val)
  | .same => decide ((state.store.registers (.argument .capacity)).val=(state.store.registers (.argument .start)).val)
  | .positive => decide ((word width 0).val<(state.store.registers (.argument .capacity)).val)
  | .exceeds => decide ((state.store.registers (.parameter .bits)).val<(state.store.registers (.argument .capacity)).val)
  | .firstFree => decide ((state.store.registers (.frame .current .firstReserved)).val=(word width 0).val)
  | .secondFree => decide ((state.store.registers (.frame .current .secondReserved)).val=(word width 0).val)

def targetDecision {width : Nat} (current : Frame width) : Option (Word width) :=
  if current.count.val=current.oldCapacity.val then
    let twice:=word width ((word width 2).val*current.oldCapacity.val)
    if twice.val<(word width 4).val then some (word width 4) else some twice
  else if current.oldCapacity.val<(word width 8).val then none else
    if current.oldCapacity.val<(word width ((word width 4).val*current.count.val)).val then none
    else some (word width (current.oldCapacity.val/2))

def targetRaw {width : Nat} (state : StackState width) : StackState width × Option (Word width) :=
  if test state .full then
    let twice:=primitive .twice state
    let changed:=if test twice .smallDouble then primitive .minimum twice else twice
    (changed,some (changed.store.registers (.argument .start)))
  else if test state .low then (state,none) else
    if test state .dense then (state,none) else
      let changed:=primitive .half state
      (changed,some (changed.store.registers (.argument .start)))

def targetProfile {width : Nat} (state : StackState width) :=
  if test state .full then
    let twice:=primitive .twice state
    let changed:=if test twice .smallDouble then (primitive .minimum twice,3) else (twice,0)
    ((changed.1,some (changed.1.store.registers (.argument .start))),4+5+4+changed.2+2)
  else if test state .low then ((state,none),4+4+1) else
    if test state .dense then ((state,none),4+4+6+1) else
      let changed:=primitive .half state
      ((changed,some (changed.store.registers (.argument .start))),4+4+6+5+2)

theorem target_erasure {width : Nat} (state : StackState width) : targetRaw state=(targetProfile state).1 := by
  simp only [targetRaw,targetProfile]
  repeat' first | rfl | split

theorem target_result {width : Nat} (state : StackState width) : (targetRaw state).2=targetDecision (frame state) := by
  simp [targetRaw,targetDecision,test,primitive,execute,frame,WordHashFlatCaller.decode,
    WordHashCallerLayout.decode,WordHashCallerLayout.frameView,WordHashFlatCaller.write,WordHashCallerLayout.write,decide_eq_true_eq]
  repeat' first | rfl | (split <;> try simp_all only [])

theorem target_frame {width : Nat} (state : StackState width) : frame (targetRaw state).1=frame state := by
  cases hf : test state .full with
  | true =>
    cases hm : test (primitive .twice state) .smallDouble <;>
      (simp only [primitive] at hm; simp [targetRaw,hf,hm,primitive])
  | false =>
    cases hl : test state .low with
    | true => simp [targetRaw,hf,hl]
    | false =>
      cases hd : test state .dense with
      | true => simp [targetRaw,hf,hl,hd]
      | false => simp [targetRaw,hf,hl,hd,primitive]

theorem target_words {width : Nat} (state : StackState width) : (targetRaw state).1.words=state.words := by
  cases hf : test state .full with
  | true =>
    cases hm : test (primitive .twice state) .smallDouble <;>
      (simp only [primitive] at hm; simp [targetRaw,hf,hm,primitive])
  | false =>
    cases hl : test state .low with
    | true => simp [targetRaw,hf,hl]
    | false =>
      cases hd : test state .dense with
      | true => simp [targetRaw,hf,hl,hd]
      | false => simp [targetRaw,hf,hl,hd,primitive]

theorem target_heap {width : Nat} (state : StackState width) : (targetRaw state).1.store.heap=state.store.heap := by
  cases hf : test state .full with
  | true =>
    cases hm : test (primitive .twice state) .smallDouble <;>
      (simp only [primitive] at hm; simp [targetRaw,hf,hm,primitive])
  | false =>
    cases hl : test state .low with
    | true => simp [targetRaw,hf,hl]
    | false =>
      cases hd : test state .dense with
      | true => simp [targetRaw,hf,hl,hd]
      | false => simp [targetRaw,hf,hl,hd,primitive]

theorem target_work {width : Nat} (state : StackState width) : (targetProfile state).2≤32 := by
  unfold targetProfile
  dsimp only
  repeat' first | omega | (split <;> try dsimp only)

theorem target_reference {width : Nat} (heap : Word width → Word width) (current : Frame width) :
    targetDecision current=WordHashErasedPreparation.target ⟨word width 0,current.oldCapacity,current.head,current.count⟩
      (WordHashWordErase.entry ⟨heap,current.head,current.count⟩ (word width 0) current.count (word width 0) (word width 0)) := by
  simp [targetDecision,WordHashErasedPreparation.target,WordHashErasedWordProgram.test,
    WordHashErasedWordProgram.evaluate,WordHashWordProgram.contextGet]
  repeat' first | rfl | (split <;> try simp_all only [])

def loadInputs {width : Nat} (destination requested limit : Word width) (state : StackState width) :=
  execute destination requested limit .limit (execute destination requested limit .requested
    (execute destination requested limit .destination state))

theorem load_frame {width : Nat} (destination requested limit : Word width) (state : StackState width) :
    frame (loadInputs destination requested limit state)=frame state := rfl

def reservationDecision {width : Nat} (limit requested : Word width) (current : Frame width) : Option (Context width) :=
  if (word width 0).val<requested.val then
    if limit.val<requested.val then none else
      if current.firstReserved.val=(word width 0).val then
        some ⟨requested,flag width false,requested,current.secondReserved⟩
      else if current.secondReserved.val=(word width 0).val then
        some ⟨requested,flag width true,current.firstReserved,requested⟩ else none
  else none

def reservationView {width : Nat} (state : StackState width) : Context width :=
  ⟨state.store.registers (.argument .capacity),state.store.registers (.parameter .salt),
   state.store.registers (.argument .initialized),state.store.registers (.argument .live)⟩

def reserveRaw {width : Nat} (state : StackState width) : StackState width × Option (Context width) :=
  if test state .positive then
    if test state .exceeds then (state,none) else
      if test state .firstFree then
        let changed:=primitive .firstLane (primitive .secondExisting (primitive .firstRequested state))
        (changed,some (reservationView changed))
      else if test state .secondFree then
        let changed:=primitive .secondLane (primitive .secondRequested (primitive .firstExisting state))
        (changed,some (reservationView changed))
      else (state,none)
  else (state,none)

def reserveProfile {width : Nat} (state : StackState width) :=
  if test state .positive then
    if test state .exceeds then ((state,none),4+4+1) else
      if test state .firstFree then
        let changed:=primitive .firstLane (primitive .secondExisting (primitive .firstRequested state))
        ((changed,some (reservationView changed)),4+4+4+9+6)
      else if test state .secondFree then
        let changed:=primitive .secondLane (primitive .secondRequested (primitive .firstExisting state))
        ((changed,some (reservationView changed)),4+4+4+4+9+6)
      else ((state,none),4+4+4+4+1)
  else ((state,none),4+1)

theorem reserve_erasure {width : Nat} (state : StackState width) : reserveRaw state=(reserveProfile state).1 := by
  simp only [reserveRaw,reserveProfile]
  repeat' first | rfl | split

theorem reserve_result {width : Nat} (state : StackState width) :
    (reserveRaw state).2=reservationDecision (state.store.registers (.parameter .bits))
      (state.store.registers (.argument .capacity)) (frame state) := by
  simp [reserveRaw,reservationDecision,test,reservationView,primitive,execute,frame,
    WordHashFlatCaller.decode,WordHashCallerLayout.decode,WordHashCallerLayout.frameView,
    WordHashFlatCaller.write,WordHashCallerLayout.write,decide_eq_true_eq]
  repeat' first | rfl | (split <;> try simp_all only [])

theorem reserve_frame {width : Nat} (state : StackState width) : frame (reserveRaw state).1=frame state := by
  unfold reserveRaw
  dsimp only
  repeat' first | rfl | (split <;> try simp_all only [primitive,execute_frame])

theorem reserve_words {width : Nat} (state : StackState width) : (reserveRaw state).1.words=state.words := by
  unfold reserveRaw
  dsimp only
  repeat' first | rfl | (split <;> try simp_all only [primitive,execute_words])

theorem reserve_heap {width : Nat} (state : StackState width) : (reserveRaw state).1.store.heap=state.store.heap := by
  unfold reserveRaw
  dsimp only
  repeat' first | rfl | (split <;> try simp_all only [primitive,execute_heap])

theorem reserve_work {width : Nat} (state : StackState width) : (reserveProfile state).2≤64 := by
  unfold reserveProfile
  dsimp only
  repeat' first | omega | (split <;> try dsimp only)

theorem reservation_reference {width : Nat} (heap : Word width → Word width) (limit requested : Word width) (current : Frame width) :
    reservationDecision limit requested current=
      (WordHashErasedPreparation.reserve limit ⟨current.firstReserved,current.secondReserved,heap⟩ requested).map
        (fun pair=>(⟨requested,flag width pair.2,pair.1.first,pair.1.second⟩ : Context width)) := by
  simp [reservationDecision,WordHashErasedPreparation.reserve,WordHashErasedWordProgram.test,
    WordHashErasedWordProgram.evaluate,WordHashWordProgram.contextGet]
  repeat' first | rfl | (split <;> try simp_all only [])

def enteredCode : WordHashResidentIR.Code :=
  .sequence WordHashResidentLifecycle.enterCode WordHashResidentLifecycle.normalizeCode

def finishDecision {width : Nat} (limit : Word width) (current : Frame width)
    (supply selected : Option (Word width)) : Option (Frame width) :=
  match selected with
  | none => some current
  | some destination => match supply with
    | none => none
    | some requested =>
      if requested.val=destination.val then
        match reservationDecision limit requested current with
        | none => none
        | some context => some (WordHashErasedResidentIR.run context enteredCode current)
      else none

def finishRaw {width : Nat} (limit : Word width) (supply selected : Option (Word width)) (state : StackState width) :
    StackState width × Option (Frame width) :=
  match selected with
  | none => (state,some (frame state))
  | some destination => match supply with
    | none => (state,none)
    | some requested =>
      let loaded:=loadInputs destination requested limit state
      if test loaded .same then
        let reserved:=reserveRaw loaded
        match reserved.2 with
        | none => (reserved.1,none)
        | some context =>
          let entered:=WordHashInteriorFrame.raw context enteredCode (frame reserved.1) reserved.1
          (entered.1,some entered.2)
      else (loaded,none)

def finishProfile {width : Nat} (limit : Word width) (supply selected : Option (Word width)) (state : StackState width) :=
  match selected with
  | none => ((state,some (frame state)),17)
  | some destination => match supply with
    | none => ((state,none),2)
    | some requested =>
      let loaded:=loadInputs destination requested limit state
      let common:=10+4+2
      if test loaded .same then
        let reserved:=reserveProfile loaded
        match reserved.1.2 with
        | none => ((reserved.1.1,none),common+reserved.2+2)
        | some context =>
          let entered:=WordHashInteriorFrame.profile context enteredCode (frame reserved.1.1) reserved.1.1
          ((entered.1.1,some entered.1.2),common+reserved.2+15+entered.2+2)
      else ((loaded,none),common+1)

theorem finish_erasure {width : Nat} (limit : Word width) (supply selected : Option (Word width)) (state : StackState width) :
    finishRaw limit supply selected state=(finishProfile limit supply selected state).1 := by
  simp only [finishRaw,finishProfile,←reserve_erasure,←WordHashInteriorFrame.erasure]
  repeat' first | rfl | split

theorem finish_result {width : Nat} (limit : Word width) (supply selected : Option (Word width)) (state : StackState width) :
    (finishRaw limit supply selected state).2=finishDecision limit (frame state) supply selected := by
  cases selected <;> cases supply <;> simp only [finishRaw,finishDecision]
  all_goals first | rfl | skip
  simp only [reserve_result,WordHashInteriorFrame.result,reserve_frame,load_frame]
  simp [loadInputs,test,execute,WordHashFlatCaller.write,WordHashCallerLayout.write,frame,
    WordHashFlatCaller.decode,WordHashCallerLayout.decode,WordHashCallerLayout.frameView,decide_eq_true_eq]
  repeat' first | rfl | (split <;> try simp_all only [])

theorem finish_words {width : Nat} (limit : Word width) (supply selected : Option (Word width)) (state : StackState width) :
    (finishRaw limit supply selected state).1.words=state.words := by
  cases selected <;> cases supply <;> simp only [finishRaw]
  all_goals repeat' first | rfl | (split <;> try simp_all only [WordHashInteriorFrame.words,reserve_words,loadInputs,execute_words])

theorem finish_heap {width : Nat} (limit : Word width) (supply selected : Option (Word width)) (state : StackState width) :
    (finishRaw limit supply selected state).1.store.heap=state.store.heap := by
  cases selected <;> cases supply <;> simp only [finishRaw]
  all_goals repeat' first | rfl | (split <;> try simp_all only [WordHashInteriorFrame.heap,reserve_heap,loadInputs,execute_heap])

theorem finish_work {width : Nat} (limit : Word width) (supply selected : Option (Word width)) (state : StackState width) :
    (finishProfile limit supply selected state).2≤256 := by
  have hr : ∀ s : StackState width,(reserveProfile s).2≤64 := reserve_work
  have he : ∀ (context : Context width) (s : StackState width),
      (WordHashInteriorFrame.profile context enteredCode (frame s) s).2≤131 := by
    intro context s
    rw [WordHashInteriorFrame.work]
    have h:=WordHashResidentLifecycle.enter_normalized_work context (frame s)
    change (WordHashResidentIR.run context enteredCode (frame s)).2≤57 at h
    omega
  cases selected with
  | none => change 17≤256;decide
  | some destination =>
    cases supply with
    | none => change 2≤256;decide
    | some requested =>
      have hr0:=hr (loadInputs destination requested limit state)
      unfold finishProfile
      dsimp only
      split
      · generalize hx : reserveProfile (loadInputs destination requested limit state)=reserved at hr0 ⊢
        rcases reserved with ⟨⟨returned,context⟩,charge⟩
        dsimp only at hr0 ⊢
        cases context with
        | none => dsimp only;omega
        | some context =>
          have he0:=he context returned
          dsimp only
          omega
      · omega

def innerRaw {width : Nat} (limit : Word width) (frameInput : Frame width) (supply : Option (Word width)) (state : StackState width) :=
  let normalized:=WordHashInteriorFrame.normalizeRaw frameInput state
  if WordHashInteriorSelector.test normalized.1.store .migrating then (normalized.1,some normalized.2) else
    let selected:=targetRaw normalized.1
    finishRaw limit supply selected.2 selected.1

def innerProfile {width : Nat} (limit : Word width) (frameInput : Frame width) (supply : Option (Word width)) (state : StackState width) :=
  let normalized:=WordHashInteriorFrame.normalizeProfile frameInput state
  if WordHashInteriorSelector.test normalized.1.1.store .migrating then
    ((normalized.1.1,some normalized.1.2),normalized.2+4+2)
  else
    let selected:=targetProfile normalized.1.1
    let out:=finishProfile limit supply selected.1.2 selected.1.1
    (out.1,normalized.2+4+selected.2+out.2+2)

theorem inner_erasure {width : Nat} (limit : Word width) (frameInput : Frame width) (supply : Option (Word width)) (state : StackState width) :
    innerRaw limit frameInput supply state=(innerProfile limit frameInput supply state).1 := by
  simp only [innerRaw,innerProfile,←WordHashInteriorFrame.normalize_erasure,←target_erasure,←finish_erasure]
  split <;> rfl

theorem reservation_enter {width : Nat} (heap : Word width → Word width) (current : Frame width)
    (limit requested : Word width) :
    (match reservationDecision limit requested current with
      | none => none
      | some context => some (WordHashErasedResidentIR.run context enteredCode current))=
    (match WordHashErasedPreparation.reserve limit ⟨current.firstReserved,current.secondReserved,heap⟩ requested with
      | none => none
      | some (next,lane) => some (WordHashErasedResidentIR.run
          ⟨requested,flag width lane,next.first,next.second⟩ enteredCode current)) := by
  rw [reservation_reference heap]
  cases WordHashErasedPreparation.reserve limit ⟨current.firstReserved,current.secondReserved,heap⟩ requested with
  | none => rfl
  | some pair => rcases pair with ⟨next,lane⟩;rfl

theorem inner_result {width : Nat} (limit : Word width) (heap : Word width → Word width) (frameInput : Frame width)
    (supply : Option (Word width)) (state : StackState width) :
    (innerRaw limit frameInput supply state).2=WordHashErasedPreparation.prepare limit heap frameInput supply := by
  have hv : frame (WordHashInteriorFrame.normalizeRaw frameInput state).1=(WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frameInput) := by
    have h:=WordHashInteriorFrame.output (WordHashResidentPreparation.emptyContext width)
      WordHashResidentLifecycle.normalizeCode frameInput state
    change (WordHashFlatCaller.decode (WordHashInteriorFrame.raw (WordHashResidentPreparation.emptyContext width)
      WordHashResidentLifecycle.normalizeCode frameInput state).1.store).active.frame=_
    rw [h]
  have hm : WordHashInteriorSelector.test (WordHashInteriorFrame.normalizeRaw frameInput state).1.store .migrating=
      decide ((WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frameInput).tag.val=1) := by
    change decide ((frame (WordHashInteriorFrame.normalizeRaw frameInput state).1).tag.val=1)=_
    rw [hv]
  unfold innerRaw WordHashErasedPreparation.prepare
  dsimp only
  rw [hm]
  by_cases ht : (WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frameInput).tag.val=1
  · simp [ht,WordHashInteriorFrame.normalize_result]
  · simp only [ht,decide_false,Bool.false_eq_true,ite_false]
    rw [finish_result,target_result,target_frame,hv]
    rw [←target_reference heap (WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frameInput)]
    cases hs : targetDecision (WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frameInput) with
    | none => rfl
    | some destination =>
      cases supply with
      | none => rfl
      | some requested =>
        simp only [finishDecision,WordHashErasedWordProgram.test,WordHashErasedWordProgram.evaluate,WordHashWordProgram.contextGet]
        by_cases he : requested.val=destination.val
        · simp only [he,decide_true,ite_true]
          exact reservation_enter heap (WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frameInput) limit requested
        · simp only [he,decide_false,Bool.false_eq_true,ite_false]

theorem inner_words {width : Nat} (limit : Word width) (frameInput : Frame width) (supply : Option (Word width)) (state : StackState width) :
    (innerRaw limit frameInput supply state).1.words=state.words := by
  unfold innerRaw
  dsimp only
  split <;> simp only [finish_words,target_words,WordHashInteriorFrame.normalize_words]

theorem inner_heap {width : Nat} (limit : Word width) (frameInput : Frame width) (supply : Option (Word width)) (state : StackState width) :
    (innerRaw limit frameInput supply state).1.store.heap=state.store.heap := by
  unfold innerRaw
  dsimp only
  split <;> simp only [finish_heap,target_heap,WordHashInteriorFrame.normalize_heap]

theorem inner_work {width : Nat} (limit : Word width) (frameInput : Frame width) (supply : Option (Word width)) (state : StackState width) :
    (innerProfile limit frameInput supply state).2≤512 := by
  have hn:=WordHashResidentLifecycle.normalize_work (WordHashResidentPreparation.emptyContext width) frameInput
  have ht:=target_work (WordHashInteriorFrame.normalizeProfile frameInput state).1.1
  have hf:=finish_work limit supply
    (targetProfile (WordHashInteriorFrame.normalizeProfile frameInput state).1.1).1.2
    (targetProfile (WordHashInteriorFrame.normalizeProfile frameInput state).1.1).1.1
  unfold innerProfile
  dsimp only
  rw [WordHashInteriorFrame.normalize_work]
  split <;> omega

def raw {width : Nat} (limit : Word width) (_heap : Word width → Word width) (frameInput : Frame width)
    (supply : Option (Word width)) (state : StackState width) : StackState width × Option (Frame width) :=
  let saved:=WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
  let chosen:=innerRaw limit frameInput supply saved
  let result:=chosen.2
  (WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1,result)

def profile {width : Nat} (limit : Word width) (_heap : Word width → Word width) (frameInput : Frame width)
    (supply : Option (Word width)) (state : StackState width) :=
  let saved:=WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
  let chosen:=innerProfile limit frameInput supply saved.1
  let result:=chosen.1.2
  let out:=WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1.1
  ((out.1,result),saved.2+chosen.2+out.2+2)

theorem erasure {width : Nat} (limit : Word width) (heap : Word width → Word width) (frameInput : Frame width)
    (supply : Option (Word width)) (state : StackState width) : raw limit heap frameInput supply state=(profile limit heap frameInput supply state).1 := by
  simp only [raw,profile,←WordHashInteriorUnlinkCost.run_erasure,←inner_erasure]

theorem result {width : Nat} (limit : Word width) (heap : Word width → Word width) (frameInput : Frame width)
    (supply : Option (Word width)) (state : StackState width) : (raw limit heap frameInput supply state).2=WordHashErasedPreparation.prepare limit heap frameInput supply :=
  inner_result limit heap frameInput supply _

theorem restored_state {width : Nat} (limit : Word width) (heap : Word width → Word width) (frameInput : Frame width)
    (supply : Option (Word width)) (state : StackState width) :
    (raw limit heap frameInput supply state).1.store=state.store ∧ (raw limit heap frameInput supply state).1.words=state.words := by
  let saved:=WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
  let chosen:=innerRaw limit frameInput supply saved
  have hs : chosen.1.words=WordHashCallerLayout.locations.map state.store.registers++state.words := by
    simp only [chosen,saved,inner_words,WordHashInteriorRegisterStack.save_output]
  have hr:=WordHashInteriorRegisterStack.restore_complete chosen.1 state.store.registers state.words hs
  have hh : chosen.1.store.heap=state.store.heap := by simp only [chosen,saved,inner_heap,WordHashInteriorRegisterStack.save_output]
  exact ⟨WordHashInteriorCandidate.store_ext _ _ hr.1 (hr.2.2.trans hh),hr.2.1⟩

theorem store {width : Nat} (limit : Word width) (heap : Word width → Word width) (frameInput : Frame width)
    (supply : Option (Word width)) (state : StackState width) : (raw limit heap frameInput supply state).1.store=state.store := (restored_state limit heap frameInput supply state).1

theorem words {width : Nat} (limit : Word width) (heap : Word width → Word width) (frameInput : Frame width)
    (supply : Option (Word width)) (state : StackState width) : (raw limit heap frameInput supply state).1.words=state.words := (restored_state limit heap frameInput supply state).2

theorem work {width : Nat} (limit : Word width) (heap : Word width → Word width) (frameInput : Frame width)
    (supply : Option (Word width)) (state : StackState width) : (profile limit heap frameInput supply state).2≤2048 := by
  have hs:=WordHashInteriorRegisterStack.save_work state
  have hc:=inner_work limit frameInput supply (WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state).1
  have hr:=WordHashInteriorRegisterStack.restore_work
    (innerProfile limit frameInput supply (WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state).1).1.1
  unfold profile
  dsimp only
  omega

theorem reference_minimum {width : Nat} (limit : Word width) (heap : Word width → Word width) (frameInput : Frame width)
    (supply : Option (Word width)) : 8≤(WordHashResidentPreparation.prepare limit heap frameInput supply).2 := by
  unfold WordHashResidentPreparation.prepare
  dsimp only
  repeat' first | omega | (split <;> try dsimp only)

theorem work_comparison {width : Nat} (limit : Word width) (heap : Word width → Word width) (frameInput : Frame width)
    (supply : Option (Word width)) (state : StackState width) :
    (profile limit heap frameInput supply state).2≤256*(WordHashResidentPreparation.prepare limit heap frameInput supply).2 := by
  have h:=work limit heap frameInput supply state
  have hm:=reference_minimum limit heap frameInput supply
  omega

end DynamicLexBFS.WordHashInteriorPreparation
