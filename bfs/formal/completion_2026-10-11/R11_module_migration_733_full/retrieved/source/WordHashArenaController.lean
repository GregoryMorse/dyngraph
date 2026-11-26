module
public import WordHashArenaEntry

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashArenaController
open WordHashLookupPacket WordHashArenaMode
open WordHashArenaEntry (Request enter)
open WordHashResizeMode (Edit)

def prepare {width : Nat} (limit : Nat) (state : State width) (supply : Option (Request width)) : Option (State width) :=
  let current:=normalize state
  match current.layout with
  | .active _ _ _ _ _ _ => some current
  | .single cap hash slot =>
    match WordHashLazySchedule.target current.count.val cap with
    | none => some current
    | some destination =>
      match supply with
      | none => none
      | some request =>
        if request.cap=destination then
          match WordHashArena.reserve limit request.cap current.arena with
          | none => none
          | some (arena,newSlot) => some (normalize (enter current cap hash slot request arena newSlot))
        else none

theorem prepare_sound {width : Nat} (limit : Nat) (state : State width) (ho : Owned limit state)
    (contents : Nat → Option Nat) (hv : WordHashResizeMode.Valid (view limit state) contents)
    (hb : WordHashCapacity.Budget (view limit state)) (supply : Option (Request width)) (next : State width)
    (hp : prepare limit state supply=some next) :
    Owned limit next ∧ WordHashResizeMode.Valid (view limit next) contents ∧ WordHashCapacity.Budget (view limit next) ∧
      WordHashCapacity.Prepared (view limit next) ∧ WordHashResizeController.Editable (view limit next) := by
  unfold prepare at hp
  generalize he : normalize state=current at hp
  dsimp only at hp
  have hown : Owned limit current :=by rw [←he];exact normalize_owned limit state ho
  have hvalid : WordHashResizeMode.Valid (view limit current) contents :=by
    rw [←he,normalize_view];exact WordHashResizeMode.normalize_valid (view limit state) contents hv
  have hbudget : WordHashCapacity.Budget (view limit current) :=by
    rw [←he,normalize_view];exact WordHashCapacity.normalize_budget (view limit state) hb
  have hnormal : WordHashResizeMode.Normal (view limit current) :=by
    rw [←he,normalize_view];exact WordHashResizeMode.normalize_normal (view limit state)
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | active oldCap newCap oldHash newHash oldSlot newSlot =>
    simp only [] at hp
    have hn:=Option.some.inj hp;subst next
    exact ⟨hown,hvalid,hbudget,True.intro,hnormal⟩
  | single cap hash slot =>
    let s : State width:=⟨arena,.single cap hash slot,head,count,otherHead,otherCount⟩
    have hsource : view limit s=.single cap hash (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState s)) :=rfl
    have hsize:=WordHashArenaEntry.single_capacity limit s cap slot
    have hcount : (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState s)).count=count :=rfl
    cases ht : WordHashLazySchedule.target count.val cap with
    | none =>
      simp only [ht] at hp
      have hn:=Option.some.inj hp;subst next
      have href : WordHashResizeController.prepare (view limit s) none=some (view limit s) :=by
        simp only [WordHashResizeController.prepare,hsource,WordHashResizeMode.normalize,hsize,hcount,ht]
      have hs:=WordHashResizeController.prepare_sound (view limit s) contents hvalid none (view limit s) href
      have hbnext:=WordHashCapacity.prepare_budget (view limit s) hbudget none (view limit s) href
      exact ⟨hown,hs.1,hbnext.1,hbnext.2,hs.2⟩
    | some destination =>
      simp only [ht] at hp
      cases supply with
      | none => cases hp
      | some request =>
        simp only [] at hp
        by_cases hdest : request.cap=destination
        · subst destination
          rw [ite_eq_left rfl] at hp
          cases hr : WordHashArena.reserve limit request.cap arena with
          | none => rw [hr] at hp;cases hp
          | some allocated =>
            rcases allocated with ⟨nextArena,newSlot⟩
            rw [hr] at hp
            have hn:=Option.some.inj hp;subst next
            have hnewOwn:=WordHashArenaEntry.enter_owned limit s cap hash slot rfl hown request nextArena newSlot hr
            have href:=WordHashArenaEntry.selected_prepare_view limit s cap hash slot rfl hown request nextArena newSlot hr ht
            have hs:=WordHashResizeController.prepare_sound (view limit s) contents hvalid _ _ href
            have hbnext:=WordHashCapacity.prepare_budget (view limit s) hbudget _ _ href
            exact ⟨normalize_owned limit _ hnewOwn,hs.1,hbnext.1,hbnext.2,hs.2⟩
        · rw [ite_eq_right hdest] at hp;cases hp

def step {width : Nat} (limit : Nat) (state : State width) (edit : Edit width) (supply : Option (Request width)) :
    Bool × State width × Nat :=
  match prepare limit state supply with
  | none => (false,state,0)
  | some next => WordHashArenaCore.core limit next edit

theorem step_correct {width : Nat} (limit : Nat) (state : State width) (ho : Owned limit state)
    (contents : Nat → Option Nat) (hv : WordHashResizeMode.Valid (view limit state) contents)
    (hb : WordHashCapacity.Budget (view limit state)) (edit : Edit width) (supply : Option (Request width)) :
    Owned limit (step limit state edit supply).2.1 ∧
      WordHashResizeMode.Valid (view limit (step limit state edit supply).2.1)
        (if (step limit state edit supply).1 then WordHashResizeMode.effect contents edit else contents) ∧
      WordHashCapacity.Budget (view limit (step limit state edit supply).2.1) ∧ (step limit state edit supply).2.2≤4 := by
  cases hp : prepare limit state supply with
  | none => simp only [step,hp];exact ⟨ho,hv,hb,by omega⟩
  | some next =>
    have hn:=prepare_sound limit state ho contents hv hb supply next hp
    have hc:=WordHashArenaCore.core_correct limit next hn.1 contents hn.2.1 edit
    have he:=WordHashArenaCore.core_view limit next hn.1 edit
    have hstate:=congrArg (fun result=>result.2.1) he
    have hbudget:=WordHashCapacity.core_budget (view limit next) contents hn.2.1 hn.2.2.1 hn.2.2.2.1 edit
    rw [←hstate] at hbudget
    simp only [step,hp]
    exact ⟨hc.1,hc.2.1,hbudget,hc.2.2⟩

theorem step_success {width : Nat} (limit : Nat) (state : State width) (ho : Owned limit state)
    (contents : Nat → Option Nat) (hv : WordHashResizeMode.Valid (view limit state) contents)
    (hb : WordHashCapacity.Budget (view limit state)) (edit : Edit width) (supply : Option (Request width))
    (next : State width) (hp : prepare limit state supply=some next) : (step limit state edit supply).1=true := by
  have hn:=prepare_sound limit state ho contents hv hb supply next hp
  have he:=congrArg Prod.fst (WordHashArenaCore.core_view limit next hn.1 edit)
  have hs:=WordHashResizeController.core_success (view limit next) contents hn.2.1 hn.2.2.2.2 edit
  simp only [step,hp]
  exact he.trans hs

def drive {width : Nat} (limit : Nat) (state : State width) :
    List (Edit width × Option (Request width)) → State width × List (Bool × Nat)
  | [] => (state,[])
  | (edit,supply)::rest =>
    let changed:=step limit state edit supply
    let reply:=(changed.1,changed.2.2)
    let tail:=drive limit changed.2.1 rest
    (tail.1,reply::tail.2)

def replay {width : Nat} (contents : Nat → Option Nat) :
    List (Edit width × Option (Request width)) → List (Bool × Nat) → Nat → Option Nat
  | (edit,_)::rest,(success,_)::replies => replay (if success then WordHashResizeMode.effect contents edit else contents) rest replies
  | _,_ => contents

theorem history {width : Nat} (limit : Nat) (state : State width) (ho : Owned limit state)
    (contents : Nat → Option Nat) (hv : WordHashResizeMode.Valid (view limit state) contents)
    (hb : WordHashCapacity.Budget (view limit state)) (edits : List (Edit width × Option (Request width))) :
    Owned limit (drive limit state edits).1 ∧
      WordHashResizeMode.Valid (view limit (drive limit state edits).1) (replay contents edits (drive limit state edits).2) ∧
      WordHashCapacity.Budget (view limit (drive limit state edits).1) ∧
      (drive limit state edits).2.length=edits.length ∧ ∀ reply∈(drive limit state edits).2,reply.2≤4 := by
  induction edits generalizing state contents with
  | nil => exact ⟨ho,hv,hb,rfl,by intro reply hr;cases hr⟩
  | cons input rest ih =>
    obtain ⟨edit,supply⟩:=input
    have hs:=step_correct limit state ho contents hv hb edit supply
    have ht:=ih (step limit state edit supply).2.1 hs.1 _ hs.2.1 hs.2.2.1
    refine ⟨ht.1,ht.2.1,ht.2.2.1,?_,?_⟩
    · change (drive limit (step limit state edit supply).2.1 rest).2.length+1=rest.length+1
      rw [ht.2.2.2.1]
    · intro reply hr
      rcases List.mem_cons.mp hr with he | hm
      · subst reply;exact hs.2.2.2
      · exact ht.2.2.2.2 reply hm

end DynamicLexBFS.WordHashArenaController
