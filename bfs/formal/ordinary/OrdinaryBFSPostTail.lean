module
public import OrdinaryBFSPostTailScan

@[expose] public section

set_option autoImplicit false

/-! BFS:21–24. After the tail dispatch, the executing tree has the
first-layer shortest distances and predecessor choices on its emitted
prefix. The only logical field edit is at the head, the head's row is
the only adjacency row scanned, and the current bucket table is framed. -/
namespace DynamicLexBFS.OrdinaryBFSPostTail
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSInsertionWindow OrdinaryBFSParentEntry
open OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSLiveChildChain OrdinaryBFSLiveParent
open OrdinaryBFSPreTail OrdinaryBFSPreTailLoop OrdinaryBFSInsertionQueues OrdinaryBFSInitialTailRun
open OrdinaryBFSInitialParent
open OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents OrdinaryBFSFirstLayerTree OrdinaryBFSPostTailScan
open OrdinaryBFSInsertionScan
variable {α : Type} [DecidableEq α]

structure AfterTail (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α)
    (x y : α) (target write : Nat) (done : List α) (s : OrdinaryBFSParentBody.State α) : Prop where
  ready : Ready r (fromState old write) (done ++ (old.children x ++ [y])) s
  before : CoveredAt old (old.level x) (old.order.idxOf x) done
  fields : VirtualTree.fields r s.tree = AuxFields.put (oldFields old) y (some x) (some target)
  here : s.queues.here = (OrdinaryBFSInsertionQueues.start x y).here
  shortest : ∀ v ∈ done ++ (old.children x ++ [y]),
    s.tree.level v = some (movedLevel old y target v) ∧
      AtDistance (Dynamic.update true E x y) r v (movedLevel old y target v)
  parents : ∀ v ∈ done ++ (old.children x ++ [y]), v ≠ r →
    ∃ p, VirtualTree.parent r s.tree v = some p ∧ Earliest (Dynamic.update true E x y) old.order p v

theorem interpret_prefix (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α) (h : Valid E r old)
    (x y : α) (target write : Nat) (done : List α) (s : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (ready : Ready r (fromState old write) (done ++ (old.children x ++ [y])) s)
    (before : CoveredAt old (old.level x) (old.order.idxOf x) done)
    (fields : VirtualTree.fields r s.tree = AuxFields.put (oldFields old) y (some x) (some target))
    (here : s.queues.here = (OrdinaryBFSInsertionQueues.start x y).here) :
    AfterTail E r old x y target write done s := by
  have semantic := semantic_prefix E r old h x y target begins done before
  refine ⟨ready,before,fields,here,?_,?_⟩
  · intro v member
    refine ⟨?_,(semantic v member).1⟩
    have stored := congrArg (fun f : AuxFields.State α => f.level v) fields
    by_cases head : v = y
    · simpa [VirtualTree.fields,AuxFields.put,movedLevel,head] using stored
    · have oldMember : v ∈ old.order := by
        rcases List.mem_append.mp member with placed | row
        · exact ((before v).mp placed).1
        · rcases List.mem_append.mp row with child | new
          · exact (OrdinaryBFSInitialParent.child_depth E r old h x v child).1
          · exact False.elim (head (by simpa using new))
      simpa [VirtualTree.fields,AuxFields.put,movedLevel,oldFields,guardState,head,oldMember] using stored
  · intro v member nonroot
    obtain ⟨p,oldChoice,earliest⟩ := (semantic v member).2 nonroot
    have projected := congrArg (fun f : AuxFields.State α => f.parent v) fields
    have actual : VirtualTree.parent r s.tree v = movedParent old x y v := by
      exact projected
    exact ⟨p,actual.trans oldChoice,earliest⟩

structure TailFrame (r : α) (old : OrdinaryBFSState.State α) (tree : VirtualTree.State α)
    (x y : α) (target write : Nat) (before after : OrdinaryBFSParentBody.State α) : Prop where
  edited : after.tree = (OrdinaryBFSChildEdit.edit r tree x y target true false).1
  prefixRead : before.numbering.read = (fromState old write).read
  numbering : after.numbering = place (emit before.numbering (old.children x)) y
  cursor : write ≤ before.numbering.next
  quiet : ∀ v, after.tree.level v = some target → after.queues.monitor v = false

def HeadScanTrace (succ : α → List α) (old : OrdinaryBFSState.State α) (x y : α)
    (target write : Nat) (done : List α) (s : OrdinaryBFSParentBody.State α) : Prop :=
  ∃ before scan, Prefix (fromState old write) before (done ++ old.children x) ∧
    y ∉ done ++ old.children x ∧
    scanRow (place before y) s.tree.level s.tree.parent x y target (start x y) (succ y) = some scan ∧
    s.queues = scan.queues

theorem run_post_tail_trace (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (x y : α) (target : Nat) (w : Window)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) :
    let start := startBody old tree w.write x y
    let i := w.first-1
    let fuel := old.order.idxOf x-i
    ∃ lead moved done, runRange succ r (old.level x) sizes fuel i start = some lead ∧
      lead.body.state.numbering.read (old.order.idxOf x+1) = some x ∧
      runLiveParent succ r x target lead.body.state (sizes x) = some moved ∧
      AfterTail E r old x y target w.write done moved.body.state ∧
      moved.body.adjacencyVisits = (succ y).length ∧
      TailFrame r old tree x y target w.write lead.body.state moved.body.state ∧
      HeadScanTrace succ old x y target w.write done moved.body.state := by
  obtain ⟨lead,done,ran,ready,cut,unchanged,readTail,_,_,_,_⟩ :=
    run_to_tail E succ r old h tree rel.model (linked_presence r old tree rel) sizes rel.rows counts x y target w begins read
  let s := lead.body.state
  have linked : Linked r old s.tree := by rw [show s.tree = tree from unchanged.tree]; exact rel
  have qs : s.queues = OrdinaryBFSInsertionQueues.start x y := unchanged.queues
  have items : bucket s.queues.here x = [y] := by simp [qs,bucket,OrdinaryBFSInsertionQueues.start,setRow]
  have pending : s.queues.here x = some [y] := by simp [qs,OrdinaryBFSInsertionQueues.start,setRow]
  have slow : ¬fast s x (old.children x) := by intro quick; have none := quick.1; rw [pending] at none; cases none
  have distinct := tail_row_distinct E r old h x y target w done begins read ready.written.unique cut
  have grouping : ((done ++ old.children x) ++ [y]).Nodup := by simpa only [List.append_assoc] using distinct
  have childUnique : (done ++ old.children x).Nodup := (List.nodup_append.mp grouping).1
  have notChild : y ∉ old.children x := by
    intro member
    exact (List.nodup_append.mp grouping).2.2 y (List.mem_append_right _ member) y (by simp) rfl
  have yFresh : y ∉ done ++ old.children x := fun mem => (List.nodup_append.mp grouping).2.2 y mem y (by simp) rfl
  have xMem := (active_bounds old x y target begins).1
  have active : x ∈ done := (cut x).mpr ⟨xMem,Or.inl (Nat.le_refl _)⟩
  have silent (v : α) (child : v ∈ old.children x) : v ∉ bucket s.queues.here x ∧ s.queues.monitor v = false := by
    have different : v ≠ y := fun eq => notChild (eq ▸ child)
    exact ⟨by simpa only [items,List.mem_singleton] using different,by simp [qs,OrdinaryBFSInsertionQueues.start]⟩
  let before := {s with numbering := emit s.numbering (old.children x)}
  let oldOut : Result α := ⟨before,(old.children x).length,0,0⟩
  have oldRun : runChildren succ r x target s (old.children x) = some oldOut :=
    quiet_children succ r x target s (old.children x) silent
  obtain ⟨checked,computed,traversed⟩ := run_children succ r (fromState old w.write) done s x target
    (old.children x) ready active childUnique (fun v child =>
      Or.inl (child_row_present r s.tree linked.model x _ (linked.rows x) v child))
  have matched : checked = oldOut := Option.some.inj (computed.symm.trans oldRun)
  have beforeReady : Ready r (fromState old w.write) (done ++ old.children x) before := by
    simpa only [matched,oldOut] using traversed.ready
  have offered : y ∈ bucket before.queues.here x := by change y ∈ bucket s.queues.here x; simp [items]
  have unmonitored : before.queues.monitor y = false := by
    change s.queues.monitor y = false
    simp [qs,OrdinaryBFSInsertionQueues.start]
  obtain ⟨headOut,emitHead,headClaims⟩ := emit_child succ r (fromState old w.write) (done ++ old.children x)
    before x y target beforeReady (List.mem_append_left _ active) yFresh (Or.inr offered)
  have one : runChildren succ r x target before [y] = some headOut := by
    simp [runChildren,emitHead]
  have exactFields := head_emission_trace E succ r old h before linked x y target w begins read offered unmonitored headOut emitHead
  have joined := append_run succ r x target s (old.children x) [y] oldOut headOut oldRun one
  have full : runParent succ r x target s (old.children x) = some (combine oldOut headOut) := by
    simpa [runParent,slow,items] using joined
  have scanned : headOut.adjacencyVisits = (succ y).length := by
    simpa [offered] using headClaims.counts.2.2
  obtain ⟨out,actualRun,live⟩ := live_refines succ r (fromState old w.write) done s x target
    (old.children x) (sizes x) ready active (linked.rows x) (counts x) (by simpa only [items] using distinct)
  have result : out = combine oldOut headOut := Option.some.inj (actualRun.symm.trans full)
  subst out
  refine ⟨lead,_,done,ran,readTail,live,?_,?_,?_,?_⟩
  · exact interpret_prefix E r old h x y target w.write done headOut.state begins
      (by simpa only [List.append_assoc] using headClaims.ready) cut exactFields.1 (exactFields.2.1.trans (congrArg Queues.here qs))
  · simpa [combine,oldOut] using scanned
  · have beforeTree : before.tree = tree := unchanged.tree
    refine ⟨by simpa only [combine,beforeTree] using exactFields.2.2.1,unchanged.read,exactFields.2.2.2.1,?_,?_⟩
    · obtain ⟨u,found,depth,_,_,_,within,write,_⟩ := active_window E r old h x y target begins
      have same : u = w := Option.some.inj (found.symm.trans read)
      subst u
      have endOfLayer : old.ends (old.level x) = some w.last := by
        simpa [depth] using last_read old r x target w read
      have included : old.order.take w.last ⊆ done := by
        intro v mem
        exact (cut v).mpr ⟨(List.take_sublist w.last old.order).subset mem,
          Or.inl (prefix_depth E r old h _ w.last endOfLayer v mem)⟩
      have unique : (old.order.take w.last).Nodup := h.view.bfs.2.1.take
      have length := unique.length_le_of_subset included
      simp [List.length_take,Nat.min_eq_left within] at length
      rw [write,ready.written.next]
      omega
    · intro v atTarget
      change headOut.state.queues.monitor v = false
      rw [exactFields.2.2.2.2 v atTarget]
      change s.queues.monitor v = false
      simp [qs,OrdinaryBFSInsertionQueues.start]
  · obtain ⟨scan,scanned,queues⟩ := head_emission_scan succ r x y target before headOut offered unmonitored emitHead
    have beforeQueues : before.queues = OrdinaryBFSInsertionQueues.start x y := qs
    exact ⟨before.numbering,scan,beforeReady.written,yFresh,
      by simpa only [combine,beforeQueues] using scanned,queues⟩

theorem run_post_tail (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (x y : α) (target : Nat) (w : Window)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) :
    let start := startBody old tree w.write x y
    let i := w.first-1
    let fuel := old.order.idxOf x-i
    ∃ lead moved done, runRange succ r (old.level x) sizes fuel i start = some lead ∧
      lead.body.state.numbering.read (old.order.idxOf x+1) = some x ∧
      runLiveParent succ r x target lead.body.state (sizes x) = some moved ∧
      AfterTail E r old x y target w.write done moved.body.state ∧
      moved.body.adjacencyVisits = (succ y).length := by
  obtain ⟨lead,moved,done,ran,tail,emitted,ready,scanned,_,_⟩ :=
    run_post_tail_trace E succ r old h tree rel sizes counts x y target w begins read
  exact ⟨lead,moved,done,ran,tail,emitted,ready,scanned⟩

end DynamicLexBFS.OrdinaryBFSPostTail
