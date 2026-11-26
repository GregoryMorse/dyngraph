module
public import OrdinaryBFSRowCounts

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Observe the logical owner immediately before and after
each pending emission. The ordinary linked row has no relocation and
therefore needs no size update. The observer uses the same child edit,
numbering writes and scan as the existing executable. -/
namespace DynamicLexBFS.OrdinaryBFSCountedChildren
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSInsertionScan
open OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSLiveChildChain OrdinaryBFSRowCounts
variable {α : Type} [DecidableEq α]

theorem emitted_tree (succ : α → List α) (r owner v : α) (lvl : Nat) (s : State α) (out : Result α)
    (run : emitChild succ r owner v lvl s = some out) :
    out.state.tree = (OrdinaryBFSChildEdit.edit r s.tree owner v lvl
      (decide (v ∈ bucket s.queues.here owner)) (s.queues.monitor v)).1 := by
  let chosen := decide (v ∈ bucket s.queues.here owner)
  let watched := s.queues.monitor v
  let changed := OrdinaryBFSChildEdit.edit r s.tree owner v lvl chosen watched
  let next := place s.numbering v
  change (if (chosen || watched) = true then
    (scanRow next changed.1.level changed.1.parent owner v lvl s.queues (succ v)).map
      (fun item => (⟨⟨changed.1,next,item.queues⟩,1,item.inspected,changed.2⟩ : Result α))
    else some ⟨⟨changed.1,next,s.queues⟩,1,0,changed.2⟩) = some out at run
  change out.state.tree = changed.1
  by_cases active : (chosen || watched) = true
  · rw [ite_eq_left active] at run
    cases scanned : scanRow next changed.1.level changed.1.parent owner v lvl s.queues (succ v)
    · simp [scanned] at run
    · simp only [scanned,Option.map_some,Option.some.injEq] at run
      rw [←run]
  · rw [ite_eq_right active] at run
    cases run
    rfl

theorem ordinary_parents (succ : α → List α) (r owner v : α) (lvl : Nat) (s : State α) (out : Result α)
    (run : emitChild succ r owner v lvl s = some out) (ordinary : v ∉ bucket s.queues.here owner) :
    VirtualTree.parent r out.state.tree = VirtualTree.parent r s.tree := by
  rw [emitted_tree succ r owner v lvl s out run,decide_eq_false ordinary]
  unfold OrdinaryBFSChildEdit.edit
  by_cases watched : s.queues.monitor v = true
  · rw [ite_eq_left watched]
    rfl
  · simp only [ite_eq_right watched,Bool.false_eq_true,false_and,ite_false]

theorem emitted_parent_frame (succ : α → List α) (r owner v w : α) (lvl : Nat) (s : State α)
    (out : Result α) (run : emitChild succ r owner v lvl s = some out)
    (tree : VirtualTree.Model r s.tree) (vOther : v ≠ r) (parentOther : owner ≠ v)
    (known : s.tree.present owner = true) (away : w ≠ v) :
    VirtualTree.parent r out.state.tree w = VirtualTree.parent r s.tree w := by
  rw [emitted_tree succ r owner v lvl s out run]
  unfold OrdinaryBFSChildEdit.edit
  by_cases watched : s.queues.monitor v = true
  · simp [watched,VirtualLevels.setLevel,VirtualTree.parent]
  · rw [ite_eq_right watched]
    split
    · have reparent := VirtualReparent.reparent_correct_cost r s.tree owner v tree vOther parentOther known
      have field := congrArg (fun f : AuxFields.State α => f.parent w) reparent.2.1
      simpa [VirtualTree.fields,AuxFields.put,away] using field
    · rfl

def countEmission (track : Bool) (r v : α) (before after : VirtualTree.State α) (sizes : α → Nat) :
    (α → Nat) × Nat :=
  if track then
    let oldOwner := VirtualTree.parent r before v
    let newOwner := VirtualTree.parent r after v
    (moveCounts sizes oldOwner newOwner,sizeChangeUnits oldOwner newOwner)
  else (sizes,0)

theorem count_emission (succ : α → List α) (r owner v : α) (lvl : Nat) (track : Bool)
    (base : Numbering α) (done : List α) (s : State α) (out : Result α) (sizes : α → Nat)
    (active : owner ∈ done) (fresh : v ∉ done)
    (ready : Ready r base done s) (result : Emission r base done s owner v (succ v) out)
    (run : emitChild succ r owner v lvl s = some out) (oldCounts : Correct r s.tree sizes)
    (ordinary : track = false → v ∉ bucket s.queues.here owner) :
    let current := countEmission track r v s.tree out.state.tree sizes
    Correct r out.state.tree current.1 ∧ current.2 ≤ 9 ∧
      (track = false → current.1 = sizes ∧ current.2 = 0) := by
  have frame (w : α) (away : w ≠ v) : VirtualTree.parent r out.state.tree w =
      VirtualTree.parent r s.tree w :=
    emitted_parent_frame succ r owner v w lvl s out run ready.tree (fun eq => fresh (eq.symm ▸ ready.rootWritten))
      (fun eq => fresh (eq ▸ active)) (ready.donePresent owner active) away
  have correct := counts_moved r s.tree out.state.tree sizes v ready.tree result.ready.tree oldCounts frame
  cases mode : track
  · have parent := ordinary_parents succ r owner v lvl s out run (ordinary mode)
    rw [parent] at correct
    simpa [countEmission,moveCounts.eq_def] using correct
  · exact ⟨correct,size_charge _ _,by simp⟩

structure CountedChildren (α : Type) where
  body : Result α
  sizes : α → Nat
  countUnits : Nat

def runCountedChildren (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool) :
    State α → (α → Nat) → List α → Option (CountedChildren α)
  | s, sizes, [] => some ⟨⟨s,0,0,0⟩,sizes,0⟩
  | s, sizes, v::vs => do
    let first ← emitChild succ r owner v lvl s
    let observed := countEmission track r v s.tree first.state.tree sizes
    let tail ← runCountedChildren succ r owner lvl track first.state observed.1 vs
    return ⟨combine first tail.body,tail.sizes,observed.2+tail.countUnits⟩

theorem counted_children (succ : α → List α) (r owner : α) (lvl : Nat) (track : Bool)
    (base : Numbering α) (done : List α) (s : State α) (sizes : α → Nat) (xs : List α)
    (h : Ready r base done s) (active : owner ∈ done) (distinct : (done ++ xs).Nodup)
    (eligible : ∀ v ∈ xs, s.tree.present v = true ∨ v ∈ bucket s.queues.here owner)
    (counts : Correct r s.tree sizes)
    (ordinary : track = false → ∀ v ∈ xs, v ∉ bucket s.queues.here owner) :
    ∃ out, runCountedChildren succ r owner lvl track s sizes xs = some out ∧
      runChildren succ r owner lvl s xs = some out.body ∧
      Ready r base (done ++ xs) out.body.state ∧
      out.body.state.queues.here owner = s.queues.here owner ∧
      Correct r out.body.state.tree out.sizes ∧ out.countUnits ≤ 9*xs.length ∧
      (track = false → out.sizes = sizes ∧ out.countUnits = 0) := by
  induction xs generalizing done s sizes with
  | nil => exact ⟨⟨⟨s,0,0,0⟩,sizes,0⟩,rfl,rfl,by simpa using h,rfl,counts,by simp,fun _ => ⟨rfl,rfl⟩⟩
  | cons v vs ih =>
    have split : done ++ (v::vs) = (done ++ [v]) ++ vs := by simp
    have consistent : ((done ++ [v]) ++ vs).Nodup := split ▸ distinct
    have fresh : v ∉ done := fun seen =>
      (List.nodup_append.mp (List.nodup_append.mp consistent).1).2.2 v seen v (by simp) rfl
    obtain ⟨first,emitted,info⟩ := emit_child succ r base done s owner v lvl h active fresh (eligible v (by simp))
    let observed := countEmission track r v s.tree first.state.tree sizes
    obtain ⟨countCorrect,unitBound,noUpdates⟩ :=
      count_emission succ r owner v lvl track base done s first sizes active fresh h info emitted counts
        (fun test => ordinary test v (by simp))
    have validTail (w : α) (member : w ∈ vs) :
        first.state.tree.present w = true ∨ w ∈ bucket first.state.queues.here owner := by
      rcases eligible w (List.mem_cons_of_mem v member) with present | queued
      · exact Or.inl (info.preserve w present)
      · exact Or.inr (by simpa only [bucket,info.bucketFrame] using queued)
    have quietTail (test : track = false) (w : α) (member : w ∈ vs) :
        w ∉ bucket first.state.queues.here owner := by
      simpa only [bucket,info.bucketFrame] using ordinary test w (List.mem_cons_of_mem v member)
    obtain ⟨tail,tracked,plain,ready,frame,maintained,bound,unchanged⟩ :=
      ih (done ++ [v]) first.state observed.1 info.ready (List.mem_append_left _ active) consistent
        validTail countCorrect quietTail
    refine ⟨⟨combine first tail.body,tail.sizes,observed.2+tail.countUnits⟩,?_,?_,
      split.symm ▸ ready,frame.trans info.bucketFrame,maintained,?_,?_⟩
    · simp [runCountedChildren,emitted,observed,tracked]
    · simp [runChildren,emitted,plain,combine]
    · have units : observed.2 ≤ 9 := unitBound
      change observed.2+tail.countUnits ≤ 9*(v::vs).length
      simp only [List.length_cons,Nat.mul_succ]
      omega
    · intro test
      have fixed : observed.1 = sizes ∧ observed.2 = 0 := noUpdates test
      exact ⟨(unchanged test).1.trans fixed.1,by simp [fixed.2,(unchanged test).2]⟩

end DynamicLexBFS.OrdinaryBFSCountedChildren
