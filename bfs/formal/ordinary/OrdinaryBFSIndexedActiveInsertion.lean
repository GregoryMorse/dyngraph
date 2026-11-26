module
public import OrdinaryBFSIndexedFirstLayer
public import OrdinaryBFSIndexedSecondLayer
public import OrdinaryBFSIndexedInsertionSuffix
public import OrdinaryBFSInsertionEntry

@[expose] public section

set_option autoImplicit false

/-! BFS:21–25 and BFS:revised:accounting. Compose the stored insertion
guard and phase control. The core meter counts phase transitions and
endpoint work and bounds the accumulated journal. Each rotation clears
the retired row store; the exit wrapper clears the remaining scratch. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedActiveInsertion
open OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedInsertionParent
open OrdinaryBFSIndexedInsertionQueues OrdinaryBFSIndexedFirstLayer OrdinaryBFSIndexedSecondLayer
open OrdinaryBFSIndexedLevelExit OrdinaryBFSIndexedInsertionSuffix OrdinaryBFSInsertionBounds
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionEntry OrdinaryBFSInsertionQueues OrdinaryBFSCountedSecond
open OrdinaryBFSFirstLayerExit OrdinaryBFSInsertionSuffix OrdinaryBFSSecondWindow
open OrdinaryBFSInsertionWindow OrdinaryBFSPostTailRows Completion
open OrdinaryBFSDeletionCost (storedWindow stored_window)
variable {α : Type} [DecidableEq α]

def guardIndexed (r : α) (tree : VirtualTree.State α) (cached : Numbering α) : ArxivBFSInsertionGuard.State α :=
  ⟨tree.level,VirtualTree.parent r tree,fun v => (cached.index v).map (·-1)⟩

theorem guard_refines (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree)
    (cached : Numbering α) (stored : cached = fromState old cached.next) :
    guardIndexed r tree cached = guardState old := by
  have parent : VirtualTree.parent r tree = old.parent :=
    congrArg AuxFields.State.parent (linked_fields E r old tree valid linked)
  have lookup : cached.index = old.index := congrArg Numbering.index stored
  simp only [guardIndexed,guardState,parent,lookup]
  exact congrArg (fun level => (⟨level,old.parent,fun v => (old.index v).map (·-1)⟩ : ArxivBFSInsertionGuard.State α)) linked.levels

def rotateBody (s : IndexedBody α) : IndexedBody α := {s with queues := rotateIndexed s.queues}

theorem rotate_body (s : IndexedBody α) (old : OrdinaryBFSParentBody.State α) (h : BodyMatch s old) :
    BodyMatch (rotateBody s) (OrdinaryBFSSecondWindow.rotateState old) :=
  ⟨h.tree,h.numbering,rotate_refines _ _ h.queues⟩

theorem pays_after_rotate {s t : IndexedBody α} {units : Nat}
    (h : Pays (rotateBody s).queues t.queues units) : Pays s.queues t.queues units := by
  simpa only [Pays,rotateBody,rotate_journal] using h

def stopStage (run : Run α) (boundary : ExitWork) : Suffix α :=
  ⟨{run with units := run.units+boundary.units},boundary.exit,1,boundary.edits⟩

def prependStage (run : Run α) (boundary : ExitWork) (rest : Suffix α) : Suffix α :=
  ⟨joinRuns run rest.run (boundary.units+12),rest.exit,rest.levels+1,boundary.edits+rest.edits⟩

def continueIndexed (succ : α → List α) (r y : α) (target fuel : Nat) (newNode : Bool)
    (first : FirstLayer α) (a : LevelExit) : Option (Suffix α) := do
  let f := first.run.body
  let second ← secondIndexed succ r y target (a.first-1) first.last (rotateBody f) first.run.sizes
  let s := second.body
  let b ← finishIndexed a.ends newNode s.queues.laterPending target f.numbering s.numbering
  if b.exit.action = .keepGoing then do
    let more ← suffixIndexed succ r newNode fuel b.exit.first b.exit.last b.exit.depth b.exit.ends
      (rotateBody s) second.sizes
    pure (prependStage second b more)
  else pure (stopStage second b)

def continueSpec (succ : α → List α) (r y : α) (target fuel : Nat) (newNode : Bool)
    (first : LayerResult α) (sizes : α → Nat) (a : LevelExit) : Option (ActiveReturn α) := do
  let second ← runCountedSecond succ r y target (a.first-1) first sizes
  let s := second.cursor.body.state
  let b ← finishLevel a.ends newNode s.queues.laterPending target first.run.body.state.numbering s.numbering
  let ret : LayerReturn α := ⟨second,b⟩
  if b.action = .keepGoing then
    (runSuffix succ r newNode fuel (nextFrame ret)).map fromLayer
  else some (fromLayer ret)

def PhaseBudget (out : Suffix α) (overhead : Nat) : Prop :=
  out.run.units ≤ 81*out.run.children+48*out.run.adjacency+51*out.run.parents+37*out.levels+out.edits+overhead

theorem continue_refines (succ : α → List α) (r y : α) (target fuel : Nat) (newNode : Bool)
    (first : LayerResult α) (pre : FirstLayer α) (sizes : α → Nat) (a : LevelExit)
    (model : Matches pre.run first.run.body) (last : pre.last = first.last) (sizesEq : pre.run.sizes = sizes)
    (out : ActiveReturn α) (executed : continueSpec succ r y target fuel newNode first sizes a = some out) :
    ∃ ret, continueIndexed succ r y target fuel newNode pre a = some ret ∧
      BodyMatch ret.run.body out.body ∧ Marked out.body.queues ∧ ret.run.sizes = out.sizes ∧
      ret.exit = out.exit ∧ PhaseBudget ret 25 ∧ Pays pre.run.body.queues ret.run.body.queues ret.run.units := by
  cases swept : runCountedSecond succ r y target (a.first-1) first sizes with
  | none => simp [continueSpec,swept] at executed
  | some second =>
    cases finished : finishLevel a.ends newNode second.cursor.body.state.queues.laterPending target
        first.run.body.state.numbering second.cursor.body.state.numbering with
    | none => simp [continueSpec,swept,finished] at executed
    | some b =>
      obtain ⟨meter,_,ran,_,relation,unitSizes,_,unitBudget,rotatePay⟩ := second_refines succ r y target (a.first-1) first
        (rotateBody pre.run.body) (rotate_body _ _ model.model) (rotate_marked _ model.marked) sizes second swept
      have paySecond : Pays pre.run.body.queues meter.body.queues meter.units := pays_after_rotate rotatePay
      obtain ⟨boundary,cut,exit,boundaryUnits,_⟩ := finish_refines a.ends newNode
        second.cursor.body.state.queues.laterPending target first.run.body.state.numbering
        second.cursor.body.state.numbering b finished
      have ended : finishIndexed a.ends newNode meter.body.queues.laterPending target pre.run.body.numbering
          meter.body.numbering = some boundary := by
        rw [relation.model.queues.pending,model.model.numbering,relation.model.numbering]
        exact cut
      let prior : LayerReturn α := ⟨second,b⟩
      by_cases more : b.action = .keepGoing
      · cases remaining : runSuffix succ r newNode fuel (nextFrame prior) with
        | none =>
          have absent : runSuffix succ r newNode fuel (nextFrame ⟨second,b⟩) = none := remaining
          simp [continueSpec,swept,finished,ite_eq_left more,absent] at executed
        | some result =>
          have final : runSuffix succ r newNode fuel (nextFrame ⟨second,b⟩) = some result := remaining
          have shape : fromLayer result = out := by
            simpa [continueSpec,swept,finished,ite_eq_left more,final] using executed
          subst out
          obtain ⟨ret,concluded,matched,post,newSizes,outExit,tailBudget,tailPay⟩ := suffix_refines succ r newNode fuel
            (nextFrame prior) (rotateBody meter.body) (rotate_body _ _ relation.model)
            (rotate_marked _ relation.marked) result remaining
          have progressed : suffixIndexed succ r newNode fuel b.first b.last b.depth b.ends
              (rotateBody meter.body) second.sizes = some ret := concluded
          refine ⟨prependStage meter boundary ret,?_,matched,post,newSizes,outExit,?_,?_⟩
          · simp [continueIndexed,last,sizesEq,ran,ended,exit,ite_eq_left more,unitSizes,progressed]
          · unfold SuffixBudget at tailBudget
            unfold PhaseBudget
            simp only [prependStage,joinRuns]
            omega
          · have payTail : Pays meter.body.queues ret.run.body.queues ret.run.units := pays_after_rotate tailPay
            exact pays_join paySecond payTail (Nat.le_add_right _ _)
      · have shape : fromLayer prior = out := by
          simpa [continueSpec,swept,finished,ite_eq_right more,prior] using executed
        subst out
        refine ⟨stopStage meter boundary,?_,relation.model,relation.marked,unitSizes,exit,?_,
          pays_weaken paySecond (Nat.le_add_right _ _)⟩
        · simp [continueIndexed,last,sizesEq,ran,ended,exit,ite_eq_right more]
        · unfold PhaseBudget
          change meter.units+boundary.units ≤ 81*meter.children+48*meter.adjacency+51*meter.parents+37*1+boundary.edits+25
          omega

def payEntry (out : Suffix α) : Suffix α :=
  {out with run := {out.run with units := out.run.units+8}}

def activeIndexed (succ : α → List α) (r : α) (tree : VirtualTree.State α) (cached : Numbering α)
    (sizes : α → Nat) (ends : Array Nat) (x y : α) (target fuel : Nat) : Option (Suffix α) := do
  let w ← storedWindow ends r x target
  let first ← firstIndexed succ r tree cached sizes ends x y target
  let newNode := (tree.level y).isNone
  let f := first.run.body
  let a ← finishIndexed ends newNode f.queues.laterPending (target-1) {cached with next := w.write} f.numbering
  let result ← if a.exit.action = .keepGoing then do
      let rest ← continueIndexed succ r y target fuel newNode first a.exit
      pure (prependStage first.run a rest)
    else pure (stopStage first.run a)
  return payEntry result

theorem active_refines (succ : α → List α) (r : α) (old : State α) (tree : VirtualTree.State α)
    (cached : Numbering α) (stored : cached = fromState old cached.next)
    (sizes : α → Nat) (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k)
    (x y : α) (target fuel : Nat) (parent : VirtualTree.parent r tree y = old.parent y)
    (w : Window) (interval : window old r x target = some w) (tailRank : Nat) (position : old.index x = some tailRank)
    (out : ActiveReturn α) (executed : runActive succ r old tree sizes ends x y target fuel = some out) :
    ∃ ret, activeIndexed succ r tree cached sizes ends x y target fuel = some ret ∧
      BodyMatch ret.run.body out.body ∧ ret.run.sizes = out.sizes ∧ ret.exit = out.exit ∧ PhaseBudget ret 96 ∧
      journalTotal ret.run.body.queues ≤ 9+ret.run.units := by
  let newNode := (tree.level y).isNone
  let firstSizes := afterSizes sizes x (old.parent y)
  let initial := fromState old w.write
  have arrayWindow := (stored_window old ends endsSpec r x target).trans interval
  have startNumbering : {cached with next := w.write} = initial :=
    congrArg (fun n : Numbering α => {n with next := w.write}) stored
  cases ran : runFirstLayer succ r old tree sizes x y target with
  | none => simp [runActive,interval,ran] at executed
  | some first =>
    let f := first.run.body.state
    cases ended : finishLevel ends newNode f.queues.laterPending (target-1) initial f.numbering with
    | none =>
      have stop : finishLevel ends (tree.level y).isNone first.run.body.state.queues.laterPending (target-1)
          (fromState old w.write) first.run.body.state.numbering = none := ended
      simp [runActive,interval,ran,stop] at executed
    | some a =>
      have firstEnd : finishLevel ends (tree.level y).isNone first.run.body.state.queues.laterPending (target-1)
          (fromState old w.write) first.run.body.state.numbering = some a := ended
      obtain ⟨meter,swept,refines,last,sizesEq,_,budget,firstPay⟩ :=
        first_refines succ r old tree cached stored sizes ends endsSpec x y target parent w interval tailRank position first ran
      obtain ⟨boundary,cut,exit,boundaryUnits,_⟩ := finish_refines ends newNode f.queues.laterPending (target-1)
        initial f.numbering a ended
      have finished : finishIndexed ends (tree.level y).isNone meter.run.body.queues.laterPending (target-1)
          {cached with next := w.write} meter.run.body.numbering = some boundary := by
        rw [refines.model.queues.pending,refines.model.numbering,startNumbering]
        exact cut
      by_cases more : a.action = .keepGoing
      · have continued : continueSpec succ r y target fuel newNode first firstSizes a = some out := by
          simpa [runActive,continueSpec,interval,ran,firstEnd,ite_eq_left more,newNode,firstSizes] using executed
        obtain ⟨rest,completed,body,_,newSizes,exactExit,tailBudget,tailPay⟩ :=
          continue_refines succ r y target fuel newNode first meter firstSizes a refines last sizesEq out continued
        refine ⟨payEntry (prependStage meter.run boundary rest),?_,body,newSizes,exactExit,?_,?_⟩
        · have final : continueIndexed succ r y target fuel (tree.level y).isNone meter a = some rest := completed
          simp [activeIndexed,arrayWindow,swept,finished,exit,ite_eq_left more,final]
        · unfold PhaseBudget at tailBudget ⊢
          simp only [payEntry,prependStage,joinRuns]
          omega
        · unfold Pays at tailPay
          simp only [payEntry,prependStage,joinRuns]
          omega
      · have shape : (⟨f,firstSizes,a⟩ : ActiveReturn α) = out := by
          simpa [runActive,interval,ran,firstEnd,ite_eq_right more,f,firstSizes] using executed
        subst out
        refine ⟨payEntry (stopStage meter.run boundary),?_,refines.model,sizesEq,exit,?_,?_⟩
        · simp [activeIndexed,arrayWindow,swept,finished,exit,ite_eq_right more]
        · unfold PhaseBudget
          change meter.run.units+boundary.units+8 ≤
            81*meter.run.children+48*meter.run.adjacency+51*meter.run.parents+37*1+boundary.edits+96
          omega
        · simp only [payEntry,stopStage]
          omega

inductive InsertWork (α : Type) where
  | unchanged (units : Nat)
  | repaired (sweep : Suffix α)

def insertIndexed (succ : α → List α) (r : α) (tree : VirtualTree.State α) (cached : Numbering α)
    (sizes : α → Nat) (ends : Array Nat) (x y : α) (fuel : Nat) : Option (InsertWork α) :=
  match ArxivBFSInsertionGuard.start (guardIndexed r tree cached) x y with
  | .unchanged => some (.unchanged 16)
  | .missing => none
  | .sweep target => (activeIndexed succ r tree cached sizes ends x y target fuel).map fun out =>
      .repaired {out with run := {out.run with units := out.run.units+16}}

def InsertMatch (out : InsertWork α) (reference : OrdinaryBFSInsertionEntry.Result α) : Prop :=
  match out, reference with
  | .unchanged units,.unchanged => units = 16
  | .repaired new,.repaired old =>
      BodyMatch new.run.body old.body ∧ new.run.sizes = old.sizes ∧ new.exit = old.exit ∧ PhaseBudget new 112 ∧
        journalTotal new.run.body.queues ≤ 9+new.run.units
  | _,_ => False

theorem insert_indexed_refines (E : α → α → Bool) (succ : α → List α) (r : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree) (cached : Numbering α) (stored : cached = fromState old cached.next)
    (sizes : α → Nat) (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k) (x y : α) (fuel : Nat)
    (out : OrdinaryBFSInsertionEntry.Result α) (executed : OrdinaryBFSInsertionEntry.insert succ r old tree sizes ends x y fuel = some out) :
    ∃ checked, insertIndexed succ r tree cached sizes ends x y fuel = some checked ∧ InsertMatch checked out := by
  have guard := guard_refines E r old valid tree linked cached stored
  cases chosen : ArxivBFSInsertionGuard.start (guardState old) x y with
  | unchanged =>
    have shape : OrdinaryBFSInsertionEntry.Result.unchanged = out := by
      simpa [OrdinaryBFSInsertionEntry.insert,chosen] using executed
    subst out
    exact ⟨.unchanged 16,by simp [insertIndexed,guard,chosen],rfl⟩
  | missing => simp [OrdinaryBFSInsertionEntry.insert,chosen] at executed
  | sweep target =>
    cases repaired : runActive succ r old tree sizes ends x y target fuel with
    | none => simp [OrdinaryBFSInsertionEntry.insert,chosen,repaired] at executed
    | some active =>
      have shape : OrdinaryBFSInsertionEntry.Result.repaired active = out := by
        simpa [OrdinaryBFSInsertionEntry.insert,chosen,repaired] using executed
      subst out
      cases interval : window old r x target with
      | none => simp [runActive,interval] at repaired
      | some w =>
        cases position : old.index x with
        | none =>
          have first : runFirstLayer succ r old tree sizes x y target = none := by simp [runFirstLayer,interval,position]
          simp [runActive,interval,first] at repaired
        | some tailRank =>
          have parent : VirtualTree.parent r tree y = old.parent y :=
            congrArg (fun fields : AuxFields.State α => fields.parent y) (linked_fields E r old tree valid linked)
          obtain ⟨ret,ran,body,sameSizes,exit,budget,pays⟩ := active_refines succ r old tree cached stored sizes ends endsSpec
            x y target fuel parent w interval tailRank position active repaired
          refine ⟨.repaired {ret with run := {ret.run with units := ret.run.units+16}},?_,body,sameSizes,exit,?_,?_⟩
          · simp [insertIndexed,guard,chosen,ran]
          · unfold PhaseBudget at budget
            change ret.run.units+16 ≤ 81*ret.run.children+48*ret.run.adjacency+51*ret.run.parents+37*ret.levels+ret.edits+112
            omega
          · change journalTotal ret.run.body.queues ≤ 9+(ret.run.units+16)
            omega

theorem insert_core_complete (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (cached : Numbering α) (positions : cached = fromState old cached.next)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (stored : ∀ k, ends[k]? = old.ends k) (x y : α) (fuel : Nat) (V : List α)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (inUniverse : ∀ v, Reachable (Dynamic.update true E x y) r v → v ∈ V) (room : V.length+1 ≤ fuel) :
    ∃ checked, insertIndexed succ r tree cached sizes ends x y fuel = some checked ∧
      ((InsertMatch checked .unchanged ∧ Valid (Dynamic.update true E x y) r old) ∨
        ∃ out target w done, InsertMatch checked (.repaired out) ∧ window old r x target = some w ∧
          Returned (Dynamic.update true E x y) r old w.write out done) := by
  rcases insert_terminates E succ r old valid tree linked sizes counts ends stored x y fuel V
      successors inUniverse room with ⟨idle,keeps⟩ | ⟨out,target,w,done,run,cut,returned⟩
  · obtain ⟨checked,executed,same⟩ := insert_indexed_refines E succ r old valid tree linked cached positions
      sizes ends stored x y fuel .unchanged idle
    exact ⟨checked,executed,Or.inl ⟨same,keeps⟩⟩
  · obtain ⟨checked,executed,same⟩ := insert_indexed_refines E succ r old valid tree linked cached positions
      sizes ends stored x y fuel (.repaired out) run
    exact ⟨checked,executed,Or.inr ⟨out,target,w,done,same,cut,returned⟩⟩

end DynamicLexBFS.OrdinaryBFSIndexedActiveInsertion
