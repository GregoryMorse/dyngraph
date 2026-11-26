module
public import OrdinaryBFSInsertionEntry
public import OrdinaryBFSNumberingFrame

@[expose] public section

set_option autoImplicit false

/-! BFS:37. The actual insertion emits at its write cursor, or advances
over an aligned child row. Both operations protect earlier inverse slots. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionNumberingFrame
open OrdinaryBFSNumberingSweep OrdinaryBFSNumberingFrame
open OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSInsertionQueues
open OrdinaryBFSCountedChildren OrdinaryBFSCountedParent OrdinaryBFSLiveChildChain OrdinaryBFSLiveParent
open OrdinaryBFSPreTailLoop OrdinaryBFSFirstLayerExit OrdinaryBFSCountedSecond
open OrdinaryBFSParentEntry OrdinaryBFSSecondWindow OrdinaryBFSInsertionWindow
open OrdinaryBFSInsertionBounds OrdinaryBFSInsertionSuffix OrdinaryBFSInsertionEntry
variable {α : Type} [DecidableEq α]

private theorem called {A B : Type} {first : Option A} {rest : A → Option B} {out : B}
    (ran : first.bind rest = some out) : ∃ a, first = some a ∧ rest a = some out := by
  cases first with
  | none => simp at ran
  | some a => exact ⟨a,rfl,ran⟩

private theorem mapped {A B : Type} {first : Option A} {project : A → B} {out : B}
    (ran : first.map project = some out) : ∃ a, first = some a ∧ project a = out := by
  cases first with
  | none => simp at ran
  | some a => exact ⟨a,rfl,Option.some.inj ran⟩

theorem emission_frame (succ : α → List α) (r owner v : α) (level : Nat) (s : State α)
    (out : OrdinaryBFSParentBody.Result α) (ran : emitChild succ r owner v level s = some out) :
    ReadFrame s.numbering out.state.numbering := by
  unfold emitChild at ran
  dsimp only at ran
  split at ran
  · obtain ⟨_,_,matched⟩ := mapped ran
    rw [←matched]
    exact place_frame s.numbering v
  · simp only [Option.some.injEq] at ran
    rw [←ran]
    exact place_frame s.numbering v

theorem children_frame (succ : α → List α) (r owner : α) (level : Nat) (s : State α)
    (row : List α) (out : OrdinaryBFSParentBody.Result α)
    (ran : runChildren succ r owner level s row = some out) : ReadFrame s.numbering out.state.numbering := by
  induction row generalizing s out with
  | nil =>
    simp only [runChildren,Option.some.injEq] at ran
    rw [←ran]
    exact ReadFrame.refl _
  | cons v row ih =>
    simp only [runChildren] at ran
    obtain ⟨first,emitted,rest⟩ := called ran
    obtain ⟨tail,finished,chosen⟩ := called rest
    have frame := (emission_frame succ r owner v level s first emitted).trans (ih _ _ finished)
    rw [←Option.some.inj chosen]
    exact frame

theorem counted_children_frame (succ : α → List α) (r owner : α) (level : Nat) (track : Bool)
    (s : State α) (sizes : α → Nat) (row : List α) (out : CountedChildren α)
    (ran : runCountedChildren succ r owner level track s sizes row = some out) :
    ReadFrame s.numbering out.body.state.numbering := by
  induction row generalizing s sizes out with
  | nil =>
    simp only [runCountedChildren,Option.some.injEq] at ran
    rw [←ran]
    exact ReadFrame.refl _
  | cons v row ih =>
    simp only [runCountedChildren] at ran
    obtain ⟨first,emitted,rest⟩ := called ran
    obtain ⟨tail,finished,chosen⟩ := called rest
    have frame := (emission_frame succ r owner v level s first emitted).trans (ih _ _ _ finished)
    rw [←Option.some.inj chosen]
    exact frame

theorem links_frame (succ : α → List α) (r owner : α) (level fuel : Nat) (s : State α)
    (prev : OwnedChildLists.Address α) (out : CursorResult α)
    (ran : walkLinks succ r owner level fuel s prev = some out) :
    ReadFrame s.numbering out.body.state.numbering := by
  induction fuel generalizing s prev out with
  | zero =>
    unfold walkLinks at ran
    split at ran
    · rw [←Option.some.inj ran]
      exact ReadFrame.refl _
    · simp at ran
  | succ fuel ih =>
    cases child : (heapFor r s owner).next prev with
    | inl _ => simp [walkLinks,child] at ran
    | inr item =>
      obtain ⟨p,v⟩ := item
      simp only [walkLinks,child] at ran
      obtain ⟨first,emitted,rest⟩ := called ran
      obtain ⟨tail,finished,chosen⟩ := called rest
      have frame := (emission_frame succ r owner v level s first emitted).trans (ih _ _ _ finished)
      rw [←Option.some.inj chosen]
      exact frame

theorem parent_frame (succ : α → List α) (r owner : α) (level : Nat) (s : State α)
    (count : Nat) (out : CursorResult α) (ran : runLiveParent succ r owner level s count = some out) :
    ReadFrame s.numbering out.body.state.numbering := by
  unfold runLiveParent at ran
  split at ran
  · rw [←Option.some.inj ran]
    exact advance_frame s.numbering count
  · obtain ⟨chain,walk,rest⟩ := called ran
    obtain ⟨pending,finished,chosen⟩ := called rest
    rw [←Option.some.inj chosen]
    exact (links_frame succ r owner level count s _ chain walk).trans (children_frame succ r owner level _ _ pending finished)

theorem counted_parent_frame (succ : α → List α) (r owner : α) (level : Nat) (s : State α)
    (sizes : α → Nat) (out : CountedCursor α) (ran : runCountedParent succ r owner level s sizes = some out) :
    ReadFrame s.numbering out.cursor.body.state.numbering := by
  unfold runCountedParent at ran
  dsimp only at ran
  split at ran
  · rw [←Option.some.inj ran]
    exact advance_frame s.numbering (sizes owner)
  · obtain ⟨chain,walk,rest⟩ := called ran
    obtain ⟨pending,finished,chosen⟩ := called rest
    rw [←Option.some.inj chosen]
    exact (links_frame succ r owner level (sizes owner) s _ chain walk).trans
      (counted_children_frame succ r owner level true _ _ _ pending finished)

theorem range_frame (succ : α → List α) (r : α) (level : Nat) (sizes : α → Nat)
    (fuel i : Nat) (s : State α) (out : CursorResult α) (ran : runRange succ r level sizes fuel i s = some out) :
    ReadFrame s.numbering out.body.state.numbering := by
  induction fuel generalizing i s out with
  | zero =>
    simp only [runRange,Option.some.injEq] at ran
    rw [←ran]
    exact ReadFrame.refl _
  | succ fuel ih =>
    simp only [runRange] at ran
    obtain ⟨owner,_,dispatch⟩ := called ran
    obtain ⟨first,emitted,rest⟩ := called dispatch
    obtain ⟨tail,finished,chosen⟩ := called rest
    have frame := (parent_frame succ r owner (level+1) s (sizes owner) first emitted).trans (ih _ _ _ finished)
    rw [←Option.some.inj chosen]
    exact frame

theorem counted_range_frame (succ : α → List α) (r : α) (level fuel i : Nat) (s : State α)
    (sizes : α → Nat) (out : CountedCursor α) (ran : runCountedRange succ r level fuel i s sizes = some out) :
    ReadFrame s.numbering out.cursor.body.state.numbering := by
  induction fuel generalizing i s sizes out with
  | zero =>
    simp only [runCountedRange,Option.some.injEq] at ran
    rw [←ran]
    exact ReadFrame.refl _
  | succ fuel ih =>
    simp only [runCountedRange] at ran
    obtain ⟨owner,_,dispatch⟩ := called ran
    obtain ⟨first,emitted,rest⟩ := called dispatch
    obtain ⟨tail,finished,chosen⟩ := called rest
    have frame := (counted_parent_frame succ r owner (level+1) s sizes first emitted).trans (ih _ _ _ _ finished)
    rw [←Option.some.inj chosen]
    exact frame

theorem first_frame (succ : α → List α) (r : α) (old : OrdinaryBFSState.State α) (tree : VirtualTree.State α)
    (sizes : α → Nat) (x y : α) (target : Nat) (w : Window) (out : LayerResult α)
    (entry : window old r x target = some w) (ran : runFirstLayer succ r old tree sizes x y target = some out) :
    ReadFrame (fromState old w.write) out.run.body.state.numbering := by
  simp only [runFirstLayer,entry] at ran
  obtain ⟨actual,entered,inside⟩ := called ran
  have same := Option.some.inj entered
  subst actual
  obtain ⟨tailRank,_,leading⟩ := called inside
  obtain ⟨lead,prior,move⟩ := called leading
  obtain ⟨owner,_,dispatch⟩ := called move
  obtain ⟨moved,relocated,sweep⟩ := called dispatch
  obtain ⟨rest,finished,chosen⟩ := called sweep
  rw [←Option.some.inj chosen]
  exact (range_frame succ r (target-1) sizes _ _ _ lead prior).trans
    ((parent_frame succ r owner target _ _ moved relocated).trans (range_frame succ r (target-1) _ _ _ _ rest finished))

theorem second_frame (succ : α → List α) (r y : α) (target previous : Nat)
    (first : LayerResult α) (sizes : α → Nat) (out : CountedCursor α)
    (ran : runCountedSecond succ r y target previous first sizes = some out) :
    ReadFrame first.run.body.state.numbering out.cursor.body.state.numbering := by
  obtain ⟨head,through,finish⟩ := called ran
  obtain ⟨rank,_,leading⟩ := called through
  obtain ⟨before,prior,move⟩ := called leading
  obtain ⟨owner,_,dispatch⟩ := called move
  obtain ⟨picked,selected,chosen⟩ := called dispatch
  have shape := Option.some.inj chosen
  subst head
  obtain ⟨tail,endRun,done⟩ := mapped finish
  rw [←done]
  exact (range_frame succ r target sizes _ _ _ before prior).trans
    ((counted_parent_frame succ r owner (target+1) _ _ picked selected).trans
      (counted_range_frame succ r target _ _ _ _ tail endRun))

theorem layer_frame (succ : α → List α) (r : α) (newNode : Bool) (f : Frame α) (out : LayerReturn α)
    (ran : runLayer succ r newNode f = some out) :
    ReadFrame f.state.numbering out.raw.cursor.body.state.numbering := by
  obtain ⟨counted,range,finish⟩ := called ran
  obtain ⟨exit,_,chosen⟩ := called finish
  rw [←Option.some.inj chosen]
  exact counted_range_frame succ r _ _ _ _ _ counted range

theorem suffix_frame (succ : α → List α) (r : α) (newNode : Bool) (fuel : Nat)
    (f : Frame α) (out : LayerReturn α) (ran : runSuffix succ r newNode fuel f = some out) :
    ReadFrame f.state.numbering out.raw.cursor.body.state.numbering := by
  induction fuel generalizing f with
  | zero => simp [runSuffix] at ran
  | succ fuel ih =>
    simp only [runSuffix] at ran
    obtain ⟨layer,swept,rest⟩ := called ran
    have oneLayer := layer_frame succ r newNode f layer swept
    by_cases again : layer.exit.action = .keepGoing
    · exact oneLayer.trans (ih _ (by simpa only [ite_eq_left again] using rest))
    · have same : some layer = some out := by simpa only [ite_eq_right again] using rest
      rw [←Option.some.inj same]
      exact oneLayer

theorem active_frame (succ : α → List α) (r : α) (old : OrdinaryBFSState.State α) (tree : VirtualTree.State α)
    (sizes : α → Nat) (ends : Array Nat) (x y : α) (target fuel : Nat) (w : Window) (out : ActiveReturn α)
    (entry : window old r x target = some w) (ran : runActive succ r old tree sizes ends x y target fuel = some out) :
    ReadFrame (fromState old w.write) out.body.numbering := by
  simp only [runActive,entry] at ran
  obtain ⟨actual,entered,inside⟩ := called ran
  have same := Option.some.inj entered
  subst actual
  obtain ⟨first,ranFirst,check⟩ := called inside
  obtain ⟨a,_,act⟩ := called check
  have early := first_frame succ r old tree sizes x y target w first entry ranFirst
  by_cases go : a.action = .keepGoing
  · simp only [ite_eq_left go] at act
    obtain ⟨second,ranSecond,checkSecond⟩ := called act
    obtain ⟨b,_,actSecond⟩ := called checkSecond
    have across := early.trans (second_frame succ r y target _ first _ second ranSecond)
    by_cases more : b.action = .keepGoing
    · simp only [ite_eq_left more] at actSecond
      obtain ⟨final,later,same⟩ := mapped actSecond
      rw [←same]
      exact across.trans (suffix_frame succ r _ fuel _ final later)
    · simp only [ite_eq_right more] at actSecond
      rw [←Option.some.inj actSecond]
      exact across
  · simp only [ite_eq_right go] at act
    rw [←Option.some.inj act]
    exact early

omit [DecidableEq α] in
theorem finish_level_frame (ends : Array Nat) (newNode pending : Bool) (owner : Nat)
    (before after : Numbering α) (out : LevelExit)
    (ran : finishLevel ends newNode pending owner before after = some out) :
    out.depth = owner+1 ∧ ∀ k ≤ owner, k < ends.size → out.ends[k]? = ends[k]? := by
  let updated := writeEnd ends newNode (owner+1) (after.next-1)
  obtain ⟨prior,_,returned⟩ := called ran
  let action := decideExit newNode pending (after.next-1) after.indexSize after.readSize prior
  have shape : (⟨before.next,after.next-1,owner+1,action,trim updated (owner+1) action⟩ : LevelExit) = out :=
    Option.some.inj returned
  rw [←shape]
  refine ⟨rfl,?_⟩
  intro k beforeDepth allocated
  change (trim updated (owner+1) action)[k]? = ends[k]?
  have still : k < updated.size :=
    Nat.lt_of_lt_of_le allocated (write_size_mono ends newNode _ _)
  have untrimmed : (trim updated (owner+1) action)[k]? = updated[k]? := by
    cases action with
    | keepGoing => rfl
    | full => rw [(trim_reads updated (owner+1) k).1,ite_eq_left (by omega)]
    | empty => rw [(trim_reads updated (owner+1) k).2,ite_eq_left (by omega)]
  exact untrimmed.trans (write_keeps_earlier ends newNode _ _ _ (by omega) allocated)

theorem layer_ends_frame (succ : α → List α) (r : α) (newNode : Bool) (f : Frame α) (out : LayerReturn α)
    (ran : runLayer succ r newNode f = some out) :
    out.exit.depth = f.ownerDepth+1 ∧
      ∀ k ≤ f.ownerDepth, k < f.ends.size → out.exit.ends[k]? = f.ends[k]? := by
  obtain ⟨counted,_,finish⟩ := called ran
  obtain ⟨exit,closed,chosen⟩ := called finish
  rw [←Option.some.inj chosen]
  exact finish_level_frame f.ends newNode _ _ _ _ exit closed

theorem suffix_ends_frame (succ : α → List α) (r : α) (newNode : Bool) (fuel : Nat)
    (f : Frame α) (out : LayerReturn α) (ran : runSuffix succ r newNode fuel f = some out)
    (k : Nat) (depth : k ≤ f.ownerDepth) (allocated : k < f.ends.size) :
    out.exit.ends[k]? = f.ends[k]? := by
  induction fuel generalizing f with
  | zero => simp [runSuffix] at ran
  | succ fuel ih =>
    simp only [runSuffix] at ran
    obtain ⟨layer,swept,rest⟩ := called ran
    obtain ⟨newDepth,same⟩ := layer_ends_frame succ r newNode f layer swept
    have kept := same k depth allocated
    by_cases again : layer.exit.action = .keepGoing
    · have nextDepth : k ≤ (nextFrame layer).ownerDepth := by
        change k ≤ layer.exit.depth
        omega
      have nextSlot : k < (nextFrame layer).ends.size := by
        change k < layer.exit.ends.size
        rw [Array.getElem?_eq_getElem allocated] at kept
        exact (Array.getElem?_eq_some_iff.mp kept).1
      exact (ih _ (by simpa only [ite_eq_left again] using rest) nextDepth nextSlot).trans kept
    · have same : some layer = some out := by simpa only [ite_eq_right again] using rest
      rw [←Option.some.inj same]
      exact kept

theorem active_ends_frame (succ : α → List α) (r : α) (old : OrdinaryBFSState.State α) (tree : VirtualTree.State α)
    (sizes : α → Nat) (ends : Array Nat) (x y : α) (target fuel : Nat) (w : Window) (out : ActiveReturn α)
    (entry : window old r x target = some w) (ran : runActive succ r old tree sizes ends x y target fuel = some out)
    (k : Nat) (earlier : k < target) (allocated : k < ends.size) :
    out.exit.ends[k]? = ends[k]? := by
  simp only [runActive,entry] at ran
  obtain ⟨actual,entered,inside⟩ := called ran
  have same := Option.some.inj entered
  subst actual
  obtain ⟨first,_,check⟩ := called inside
  obtain ⟨a,firstEnd,act⟩ := called check
  have firstFrame := (finish_level_frame ends _ _ _ _ _ a firstEnd).2 k (by omega) allocated
  have firstSlot : k < a.ends.size := by
    rw [Array.getElem?_eq_getElem allocated] at firstFrame
    exact (Array.getElem?_eq_some_iff.mp firstFrame).1
  by_cases go : a.action = .keepGoing
  · simp only [ite_eq_left go] at act
    obtain ⟨second,_,checkSecond⟩ := called act
    obtain ⟨b,secondEnd,actSecond⟩ := called checkSecond
    obtain ⟨bDepth,bFrame⟩ := finish_level_frame a.ends _ _ target _ _ b secondEnd
    have secondFrame := bFrame k (by omega) firstSlot
    by_cases more : b.action = .keepGoing
    · simp only [ite_eq_left more] at actSecond
      obtain ⟨final,later,same⟩ := mapped actSecond
      have bSlot : k < b.ends.size := by
        rw [Array.getElem?_eq_getElem firstSlot] at secondFrame
        exact (Array.getElem?_eq_some_iff.mp secondFrame).1
      rw [←same]
      exact (suffix_ends_frame succ r _ fuel _ final later k (by change k ≤ b.depth; omega) bSlot).trans
        (secondFrame.trans firstFrame)
    · simp only [ite_eq_right more] at actSecond
      rw [←Option.some.inj actSecond]
      exact secondFrame.trans firstFrame
  · simp only [ite_eq_right go] at act
    rw [←Option.some.inj act]
    exact firstFrame

open OrdinaryBFSInsertionFirstExit

theorem inserted_prefix_frame (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (valid : OrdinaryBFSState.Valid E r old)
    (tree : VirtualTree.State α) (sizes : α → Nat) (ends : Array Nat)
    (endValues : ∀ k, ends[k]? = old.ends k) (x y : α) (target fuel : Nat) (w : Window)
    (out : ActiveReturn α) (done : List α)
    (begins : ArxivBFSInsertionGuard.start (OrdinaryBFSState.guardState old) x y = .sweep target)
    (entry : window old r x target = some w) (ran : runActive succ r old tree sizes ends x y target fuel = some out)
    (certified : Returned (Dynamic.update true E x y) r old w.write out done) :
    OrdinaryBFSInsertionEntry.insert succ r old tree sizes ends x y fuel = some (.repaired out) ∧
      (∀ i, 0 < i → i ≤ w.last → out.body.numbering.read i = old.order[i-1]?) ∧
      (∀ v i, old.index v = some i → i ≤ w.last → out.body.numbering.index v = some i) ∧
      ∀ k ≤ old.level x, out.exit.ends[k]? = ends[k]? := by
  obtain ⟨actual,started,targetEq,_,_,_,_,write,_⟩ := active_window E r old valid x y target begins
  have equal : actual = w := Option.some.inj (started.symm.trans entry)
  subst actual
  have frame := active_frame succ r old tree sizes ends x y target fuel w out entry ran
  have slots (i : Nat) (positive : 0 < i) (earlier : i ≤ w.last) :
      out.body.numbering.read i = old.order[i-1]? := by
    have same := frame.read i (by change i < w.write; omega)
    simpa only [fromState,Nat.ne_of_gt positive,ite_false] using same
  refine ⟨by simp [OrdinaryBFSInsertionEntry.insert,begins,ran],slots,?_,?_⟩
  · intro v i oldIndex earlier
    obtain ⟨positive,original⟩ := (base_inverse E r old valid w.write).1 v i oldIndex
    have oldSlot : old.order[i-1]? = some v := by
      simpa only [fromState,Nat.ne_of_gt positive,ite_false] using original
    have enough : i-1 < done.length := by
      have next := certified.ready.written.next
      have advance := frame.next
      change w.write ≤ out.body.numbering.next at advance
      omega
    have kept := certified.ready.written.readDone (i-1) enough
    rw [show i-1+1 = i by omega] at kept
    have here := kept.symm.trans ((slots i positive earlier).trans oldSlot)
    simpa only [Nat.sub_add_cancel positive] using certified.ready.written.indexDone (i-1) v here
  · intro k earlier
    obtain ⟨_,source,_,_⟩ := ArxivBFSInsertionGuard.started_level
      (OrdinaryBFSState.guardState old) x y target begins
    have reached : x ∈ old.order := by
      by_cases reached : x ∈ old.order
      · exact reached
      · simp [OrdinaryBFSState.guardState,reached] at source
    have capacity := original_end_capacity E r old valid ends endValues x reached
    exact active_ends_frame succ r old tree sizes ends x y target fuel w out entry ran k (by omega) (by omega)

end DynamicLexBFS.OrdinaryBFSInsertionNumberingFrame
