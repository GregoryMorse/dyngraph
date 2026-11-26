module
public import OrdinaryBFSHeadEffects

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. An actual row may contain retained and scanned children.
The written order includes both, while the scan trace and adjacency
count include only the monitored and offered vertices. -/
namespace DynamicLexBFS.OrdinaryBFSMixedChildren
open OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues
open OrdinaryBFSLayerTrace OrdinaryBFSHeadEffects OrdinaryBFSCountedChildren OrdinaryBFSScanLocality
open OrdinaryBFSLiveChildChain
open OrdinaryBFSInsertionScan
variable {α : Type} [DecidableEq α]

inductive Mode (r owner v : α) (lvl : Nat) (s : State α) : Prop
  | scan (kind : Kind s owner v) (enabled : s.queues.here owner ≠ none)
  | retain (parent : VirtualTree.parent r s.tree v = some owner) (depth : s.tree.level v = some lvl)
      (unoffered : v ∉ bucket s.queues.here owner) (unmonitored : s.queues.monitor v = false)

def scanList (s : State α) (owner : α) (xs : List α) : List α :=
  xs.filter (fun v => decide (v ∈ bucket s.queues.here owner ∨ s.queues.monitor v = true))

inductive Writes (succ : α → List α) (r : α) (lvl : Nat) (base : Numbering α) :
    List α → List α → List α → State α → State α → Prop
  | empty (done : List α) (s : State α) : Writes succ r lvl base done [] [] s s
  | quiet {done row rest scans s m t}
      (tree : m.tree = s.tree) (queues : m.queues = s.queues)
      (positions : m.numbering = emit s.numbering row)
      (tail : Writes succ r lvl base (done ++ row) rest scans m t) :
      Writes succ r lvl base done (row ++ rest) scans s t
  | scan {owner done v rest scans s m t}
      (step : ScannedChild succ r owner v lvl base done s m)
      (tail : Writes succ r lvl base (done ++ [v]) rest scans m t) :
      Writes succ r lvl base done (v::rest) (v::scans) s t

theorem writes_of_scans (succ : α → List α) (r owner : α) (lvl : Nat) (base : Numbering α)
    (done xs : List α) (s t : State α) (trace : Trace succ r owner lvl base done xs s t) :
    Writes succ r lvl base done xs xs s t := by
  induction trace with
  | empty same => rw [same]; exact .empty _ _
  | step observed _ ih => exact .scan observed ih

theorem append_writes (succ : α → List α) (r : α) (lvl : Nat) (base : Numbering α)
    (done xs ys firstScans nextScans : List α) (s t u : State α)
    (first : Writes succ r lvl base done xs firstScans s t)
    (next : Writes succ r lvl base (done ++ xs) ys nextScans t u) :
    Writes succ r lvl base done (xs ++ ys) (firstScans ++ nextScans) s u := by
  induction first with
  | empty => simpa only [List.append_nil,List.nil_append] using next
  | quiet tree queues positions tail ih =>
    have joined := ih (by simpa only [List.append_assoc] using next)
    simpa only [List.append_assoc] using Writes.quiet tree queues positions joined
  | scan step tail ih =>
    exact .scan step (ih (by simpa only [List.append_assoc,List.singleton_append] using next))

theorem scans_sublist (succ : α → List α) (r : α) (lvl : Nat) (base : Numbering α)
    (done xs scans : List α) (s t : State α) (trace : Writes succ r lvl base done xs scans s t) :
    scans.Sublist xs := by
  induction trace with
  | empty => exact .slnil
  | quiet _ _ _ _ ih => exact ih.trans (List.sublist_append_right _ _)
  | scan _ _ ih => exact .cons_cons _ ih

theorem unvisited_fields (succ : α → List α) (r : α) (lvl : Nat) (base : Numbering α)
    (done xs scans : List α) (s t : State α) (trace : Writes succ r lvl base done xs scans s t)
    (v : α) (outside : v ∉ xs) :
    VirtualTree.parent r t.tree v = VirtualTree.parent r s.tree v ∧ t.tree.level v = s.tree.level v := by
  induction trace with
  | empty => exact ⟨rfl,rfl⟩
  | quiet tree _ _ rest ih =>
    have after := ih (fun mem => outside (List.mem_append_right _ mem))
    simpa only [tree] using after
  | scan step rest ih =>
    have other : _ := fun eq => outside (List.mem_cons.mpr (Or.inl eq))
    have after := ih (fun mem => outside (List.mem_cons_of_mem _ mem))
    exact ⟨after.1.trans (step.parent v other),after.2.trans (step.level v other)⟩

theorem writes_frame (succ : α → List α) (r : α) (lvl : Nat) (base : Numbering α)
    (done xs scans : List α) (s t : State α) (trace : Writes succ r lvl base done xs scans s t) :
    (∀ p ∈ done, t.queues.here p = s.queues.here p) ∧
    (∀ v, s.queues.exclude v = true → t.queues.exclude v = true) ∧
    (∀ v, v ∉ xs → (s.queues.exclude v = true ∨ ∃ p ∈ done, VirtualTree.parent r s.tree v = some p) →
      t.queues.monitor v = s.queues.monitor v) := by
  induction trace with
  | empty => exact ⟨fun _ _ => rfl,fun _ marked => marked,fun _ _ _ => rfl⟩
  | quiet tree queues _ rest ih =>
    refine ⟨?_,?_,?_⟩
    · intro p member
      exact (ih.1 p (List.mem_append_left _ member)).trans (congrArg (fun q => q.here p) queues)
    · intro v marked
      apply ih.2.1
      simpa only [queues] using marked
    · intro v absent safeWatch
      have later := ih.2.2 v (fun mem => absent (List.mem_append_right _ mem))
        (safeWatch.imp (fun mark => by simpa only [queues] using mark)
          (fun ⟨p,mem,parent⟩ => ⟨p,List.mem_append_left _ mem,by simpa only [tree] using parent⟩))
      simpa only [queues] using later
  | @scan owner done q xs scans s m t step rest ih =>
    obtain ⟨run,result,queues⟩ := step.scan
    have localFrame := scan_local (place s.numbering q) m.tree.level m.tree.parent owner q lvl (succ q) s.queues run result
    have markedAfter (v : α) (marked : s.queues.exclude v = true) : m.queues.exclude v = true := by
      rw [queues]
      exact localFrame.excluded v marked
    refine ⟨?_,fun v marked => ih.2.1 v (markedAfter v marked),?_⟩
    · intro p member
      have other : p ≠ q := fun same => step.fresh (same ▸ member)
      rw [ih.1 p (List.mem_append_left _ member),queues]
      exact localFrame.here p other
    · intro v absent safeWatch
      have other : v ≠ q := fun same => absent (List.mem_cons.mpr (Or.inl same))
      have qRoot : q ≠ r := fun same => step.fresh (same.symm ▸ step.ready.rootWritten)
      have watch : m.queues.monitor v = s.queues.monitor v := by
        rw [queues]
        apply localFrame.monitor
        refine safeWatch.imp id ?_
        rintro ⟨p,member,stored⟩ raw
        have now := (VirtualTree.raw_nonroot r m.tree v q qRoot).mpr raw
        have same := Option.some.inj (stored.symm.trans ((step.parent v other).symm.trans now))
        exact step.fresh (same ▸ member)
      have afterProtected : m.queues.exclude v = true ∨
          ∃ p ∈ done ++ [q], VirtualTree.parent r m.tree v = some p :=
        safeWatch.imp (markedAfter v) (fun ⟨p,mem,stored⟩ =>
        ⟨p,List.mem_append_left _ mem,(step.parent v other).trans stored⟩)
      exact (ih.2.2 v (fun mem => absent (List.mem_cons_of_mem _ mem)) afterProtected).trans watch

theorem kind_scans (s : State α) (owner v : α) (kind : Kind s owner v) :
    v ∈ bucket s.queues.here owner ∨ s.queues.monitor v = true := by
  by_cases queued : v ∈ bucket s.queues.here owner
  · exact Or.inl queued
  · exact Or.inr (by rw [Kind,ite_eq_right queued] at kind; exact kind.2)

theorem mixed_children (succ : α → List α) (r owner : α) (lvl : Nat) (base : Numbering α)
    (done xs : List α) (s : State α) (out : Result α)
    (ready : Ready r base done s) (active : owner ∈ done) (ownerRoot : owner ≠ r)
    (ownerLevel : (s.tree.level owner).getD 0+1 = lvl) (distinct : (done ++ xs).Nodup)
    (modes : ∀ v ∈ xs, Mode r owner v lvl s) (run : runChildren succ r owner lvl s xs = some out) :
    (∀ v ∈ xs, VirtualTree.parent r out.state.tree v = some owner ∧ out.state.tree.level v = some lvl) ∧
    Writes succ r lvl base done xs (scanList s owner xs) s out.state ∧
    out.adjacencyVisits = ((scanList s owner xs).map (fun v => (succ v).length)).sum := by
  induction xs generalizing done s out with
  | nil =>
    simp only [runChildren,Option.some.injEq] at run
    subst out
    exact ⟨by simp,.empty _ _,rfl⟩
  | cons v vs ih =>
    have apart : ((done ++ [v]) ++ vs).Nodup := by simpa using distinct
    have fresh : v ∉ done := fun mem =>
      (List.nodup_append.mp (List.nodup_append.mp apart).1).2.2 v mem v (by simp) rfl
    have different : owner ≠ v := fun eq => fresh (eq ▸ active)
    have vRoot : v ≠ r := fun eq => fresh (eq.symm ▸ ready.rootWritten)
    have eligible : s.tree.present v = true ∨ v ∈ bucket s.queues.here owner := by
      cases modes v (by simp) with
      | scan kind _ =>
        exact (kind_scans s owner v kind).elim Or.inr (fun mon => Or.inl (ready.monitored v mon))
      | retain parent depth _ _ =>
        exact Or.inl ((ready.tree.level_present v).mp ⟨_,depth⟩)
    obtain ⟨first,executed,info⟩ := emit_child succ r base done s owner v lvl ready active fresh eligible
    have localQueues := emitted_queue_local succ r owner v lvl s first executed
    have frame (w : α) (away : w ≠ v) : VirtualTree.parent r first.state.tree w =
        VirtualTree.parent r s.tree w :=
      emitted_parent_frame succ r owner v w lvl s first executed ready.tree vRoot different
        (ready.donePresent owner active) away
    have bucketEq : bucket first.state.queues.here owner = bucket s.queues.here owner :=
      by simp only [bucket,info.bucketFrame]
    have watchEq (w : α) (mem : w ∈ vs) : first.state.queues.monitor w = s.queues.monitor w := by
      have away : w ≠ v := fun eq => (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1 (eq ▸ mem)
      cases modes w (List.mem_cons_of_mem _ mem) with
      | scan kind _ =>
        exact localQueues.monitor w (Or.inl ((kind_scans s owner w kind).elim
          (fun pick => ready.marked.queued owner w (Or.inl pick)) (ready.marked.monitored w)))
      | retain parent _ _ _ =>
        apply localQueues.monitor w
        right
        intro isChild
        have owns := (VirtualTree.raw_nonroot r first.state.tree w v vRoot).mpr isChild
        rw [frame w away,parent] at owns
        exact different (Option.some.inj owns)
    have carry (w : α) (mem : w ∈ vs) : Mode r owner w lvl first.state := by
      have away : w ≠ v := fun eq => (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1 (eq ▸ mem)
      cases modes w (List.mem_cons_of_mem _ mem) with
      | scan kind enabled =>
        have ownerEq : (first.state.tree.parent w = some owner) ↔ s.tree.parent w = some owner := by
          rw [←VirtualTree.raw_nonroot r first.state.tree w owner ownerRoot,frame w away,
            ←VirtualTree.raw_nonroot r s.tree w owner ownerRoot]
        refine .scan ?_ (info.bucketFrame.symm ▸ enabled)
        simpa only [Kind,bucketEq,watchEq w mem,ne_eq,ownerEq] using kind
      | retain parent depth unoffered unmonitored =>
        exact .retain ((frame w away).trans parent) ((info.levelFrame w away).trans depth)
          (bucketEq.symm ▸ unoffered) ((watchEq w mem).trans unmonitored)
    have sameScans : scanList first.state owner vs = scanList s owner vs := by
      apply List.filter_congr
      intro w mem
      simp only [bucketEq,watchEq w mem]
    cases trail : runChildren succ r owner lvl first.state vs with
    | none => simp [runChildren,executed,trail] at run
    | some tail =>
      have same : combine first tail = out := by simpa [runChildren,executed,trail,combine] using run
      subst out
      have nextLevel : (first.state.tree.level owner).getD 0+1 = lvl := by
        rw [info.levelFrame owner different]
        exact ownerLevel
      obtain ⟨later,trace,paid⟩ := ih (done ++ [v]) first.state tail info.ready
        (List.mem_append_left _ active) nextLevel apart carry trail
      rw [sameScans] at trace paid
      have agrees (label : VirtualTree.parent r first.state.tree v = some owner ∧ first.state.tree.level v = some lvl) :
          ∀ w ∈ v::vs, VirtualTree.parent r tail.state.tree w = some owner ∧ tail.state.tree.level w = some lvl := by
        intro w member
        rcases List.mem_cons.mp member with head | after
        · subst w
          have absent := (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1
          have keep := unvisited_fields succ r lvl base _ vs _ first.state tail.state trace v absent
          exact ⟨keep.1.trans label.1,keep.2.trans label.2⟩
        · exact later w after
      cases modes v (by simp) with
      | scan kind enabled =>
        have needs := kind_scans s owner v kind
        have label := written_child succ r owner v lvl s first executed kind ready.tree ownerRoot vRoot different
          (ready.donePresent owner active) ownerLevel
        have firstScan : ScannedChild succ r owner v lvl base done s first.state :=
          ⟨ready,fresh,label.2,emission_scan succ r owner v lvl s first needs executed,frame,info.levelFrame,
            emitted_tree succ r owner v lvl s first executed⟩
        have scans : scanList s owner (v::vs) = v::scanList s owner vs := by simp [scanList,needs]
        refine ⟨agrees label,by rw [scans]; exact .scan firstScan trace,?_⟩
        simp [combine,scans,info.counts.2.2,needs,paid]
      | retain parent depth unoffered unmonitored =>
        have quiet : first = ⟨⟨s.tree,place s.numbering v,s.queues⟩,1,0,0⟩ := by
          simpa [emitChild,OrdinaryBFSChildEdit.edit,unoffered,unmonitored] using executed.symm
        have label : VirtualTree.parent r first.state.tree v = some owner ∧ first.state.tree.level v = some lvl := by
          rw [quiet]
          exact ⟨parent,depth⟩
        have scans : scanList s owner (v::vs) = scanList s owner vs := by simp [scanList,unoffered,unmonitored]
        have skipped : Writes succ r lvl base done (v::vs) (scanList s owner vs) s tail.state :=
          .quiet (row := [v]) (by rw [quiet]) (by rw [quiet]) (by rw [quiet]; rfl) trace
        refine ⟨agrees label,by rw [scans]; exact skipped,?_⟩
        simp [combine,scans,quiet,paid]

end DynamicLexBFS.OrdinaryBFSMixedChildren
