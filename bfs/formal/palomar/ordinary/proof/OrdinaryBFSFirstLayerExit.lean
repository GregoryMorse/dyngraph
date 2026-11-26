module
public import OrdinaryBFSRemainingLayer

@[expose] public section

set_option autoImplicit false

/-! BFS:21–24. Assemble the active initialization and the complete first
parent sweep. The exit computes the new endpoint and covers all vertices
whose updated shortest distance is at most the first affected level. -/
namespace DynamicLexBFS.OrdinaryBFSFirstLayerExit
open OrdinaryBFSState OrdinaryBFSInsertionWindow OrdinaryBFSInitialParent OrdinaryBFSNumberingSweep
open OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents OrdinaryBFSFirstLayerTree
open OrdinaryBFSPostTail OrdinaryBFSPostTailRows OrdinaryBFSAfterTailCut OrdinaryBFSRemainingLayer
open OrdinaryBFSPreTail
open OrdinaryBFSParentEntry OrdinaryBFSLiveChildChain OrdinaryBFSLiveParent OrdinaryBFSPreTailLoop
open OrdinaryBFSRemainingParent OrdinaryBFSInitialTailRun
variable {α : Type} [DecidableEq α]

structure LayerResult (α : Type) where
  run : CursorResult α
  last : Nat

def runFirstLayer (succ : α → List α) (r : α) (old : State α) (tree : VirtualTree.State α)
    (sizes : α → Nat) (x y : α) (target : Nat) : Option (LayerResult α) := do
  let w ← window old r x target
  let tailRank ← old.index x
  let lead ← runRange succ r (target-1) sizes (tailRank-w.first) (w.first-1) (startBody old tree w.write x y)
  let owner ← lead.body.state.numbering.read tailRank
  let moved ← runLiveParent succ r owner target lead.body.state (sizes owner)
  let nextSizes := afterSizes sizes x (old.parent y)
  let rest ← runRange succ r (target-1) nextSizes (w.last-tailRank) tailRank moved.body.state
  let result := ⟨combine lead.body (combine moved.body rest.body),lead.linkReads+moved.linkReads+rest.linkReads⟩
  return ⟨result,rest.body.state.numbering.next-1⟩

theorem old_cut_at_end (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x v : α) (last : Nat) (stored : old.ends (old.level x) = some last) :
    OldCut old (old.level x) last v ↔ v ∈ old.order ∧ old.level v ≤ old.level x+1 := by
  constructor
  · rintro ⟨mem,low | ⟨_,_,depth,_⟩⟩ <;> exact ⟨mem,by omega⟩
  · rintro ⟨mem,bounded⟩
    refine ⟨mem,?_⟩
    by_cases low : old.level v ≤ old.level x
    · exact Or.inl low
    · have depth : old.level v = old.level x+1 := by omega
      have notRoot : v ≠ r := by intro root; rw [root,h.view.root_level] at depth; omega
      obtain ⟨p,pMem,_,parent,levels⟩ := h.view.parents v mem notRoot
      have atParent := (level_end E r old h _ last stored).2.2.2 _ (List.idxOf_lt_length_of_mem pMem)
      rw [at_index old.order r p pMem] at atParent
      exact Or.inr ⟨p,parent,depth,atParent.mp (by omega)⟩

theorem cursor_before_tail (E : α → α → Bool) (r : α) (old : State α) (tree : VirtualTree.State α)
    (x y : α) (target write : Nat) (prior : List α) (lead moved : OrdinaryBFSParentBody.State α)
    (post : AfterTail E r old x y target write prior moved)
    (frame : TailFrame r old tree x y target write lead moved) : lead.numbering.next = prior.length+1 := by
  have length := post.ready.written.next
  rw [frame.numbering] at length
  change (emit lead.numbering (old.children x)).next+1 = (prior ++ (old.children x ++ [y])).length+1 at length
  rw [emit_next] at length
  simp only [List.length_append,List.length_cons,List.length_nil] at length
  omega

theorem prefix_before_tail (E : α → α → Bool) (r : α) (old : State α) (tree : VirtualTree.State α)
    (x y : α) (target write : Nat) (prior : List α) (lead moved : OrdinaryBFSParentBody.State α)
    (post : AfterTail E r old x y target write prior moved)
    (frame : TailFrame r old tree x y target write lead moved) : prior = old.order.take prior.length := by
  have cursor := cursor_before_tail E r old tree x y target write prior lead moved post frame
  apply List.ext_getElem?
  intro j
  by_cases earlier : j < prior.length
  · have bound : j < (prior ++ (old.children x ++ [y])).length := by simp only [List.length_append]; omega
    have read := post.ready.written.readDone j bound
    rw [List.getElem?_append_left earlier] at read
    have oldRead : moved.numbering.read (j+1) = lead.numbering.read (j+1) := by
      have below : j+1 < lead.numbering.next := by omega
      have belowHead : j+1 ≠ (emit lead.numbering (old.children x)).next := by rw [emit_next]; omega
      rw [frame.numbering]
      simp only [place,ite_eq_right belowHead,emit_keeps_early lead.numbering _ (j+1) below]
    rw [oldRead,frame.prefixRead] at read
    simpa [fromState,List.getElem?_take,earlier] using read.symm
  · rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt earlier)]
    simp [List.getElem?_take,earlier]

theorem layer_semantics (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (s : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (cut : AtCut r old x y target w w.last done s) :
    (∀ v, v ∈ done ↔ ∃ d ≤ target, AtDistance (Dynamic.update true E x y) r v d) ∧
    (∀ v ∈ done, s.tree.level v = some (movedLevel old y target v) ∧
      AtDistance (Dynamic.update true E x y) r v (movedLevel old y target v) ∧
      (v ≠ r → ∃ p, VirtualTree.parent r s.tree v = some p ∧ Earliest (Dynamic.update true E x y) old.order p v)) := by
  have level := (active_bounds old x y target begins).2.1
  have oldEnd : old.ends (old.level x) = some w.last := by simpa [level] using last_read old r x target w read
  have membership (v : α) : v ∈ done ↔ v = y ∨ (v ∈ old.order ∧ old.level v ≤ target) := by
    rw [cut.covered v,old_cut_at_end E r old h x v w.last oldEnd,level]
  have listed (v : α) (mem : v ∈ done) : movedLevel old y target v ≤ target ∧
      AtDistance (Dynamic.update true E x y) r v (movedLevel old y target v) := by
    by_cases head : v = y
    · subst v
      exact ⟨by simp [movedLevel],by simpa [movedLevel] using
        (first_distances E r old h x y target begins y target (Nat.le_refl _)).mpr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨oldMem,depth⟩ := ((membership v).mp mem).resolve_left head
      exact ⟨by simpa [movedLevel,head] using depth,by simpa [movedLevel,head] using
        (first_distances E r old h x y target begins v (old.level v) depth).mpr (Or.inr ⟨head,oldMem,rfl⟩)⟩
  constructor
  · intro v
    constructor
    · intro mem
      exact ⟨_,(listed v mem).1,(listed v mem).2⟩
    · rintro ⟨d,bounded,shortest⟩
      rcases (first_distances E r old h x y target begins v d bounded).mp shortest with ⟨head,_⟩ | ⟨_,mem,depth⟩
      · exact (membership v).mpr (Or.inl head)
      · exact (membership v).mpr (Or.inr ⟨mem,depth.symm ▸ bounded⟩)
  · intro v mem
    have depthEq := congrArg (fun f : AuxFields.State α => f.level v) cut.fields
    have parentEq := congrArg (fun f : AuxFields.State α => f.parent v) cut.fields
    refine ⟨?_,(listed v mem).2,?_⟩
    · by_cases head : v = y
      · simpa [VirtualTree.fields,AuxFields.put,movedLevel,head] using depthEq
      · have oldMem := (((membership v).mp mem).resolve_left head).1
        simpa [VirtualTree.fields,AuxFields.put,oldFields,guardState,movedLevel,head,oldMem] using depthEq
    · intro nonRoot
      by_cases head : v = y
      · subst v
        exact ⟨x,by simpa [VirtualTree.fields,AuxFields.put] using parentEq,first_parent_head E r old h x y target begins⟩
      · have oldMem := (((membership v).mp mem).resolve_left head).1
        obtain ⟨p,_,_,recorded,_⟩ := h.view.parents v oldMem nonRoot
        exact ⟨p,by simpa [VirtualTree.fields,AuxFields.put,oldFields,head,recorded] using parentEq,
          earlier_parent_preserved E r old h x y v p head oldMem nonRoot recorded⟩

theorem run_first_layer (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target) :
    ∃ w result done, window old r x target = some w ∧
      runFirstLayer succ r old tree sizes x y target = some result ∧
      AtCut r old x y target w w.last done result.run.body.state ∧ result.last = done.length ∧
      result.run.body.adjacencyVisits = (succ y).length ∧
      result.run.body.childVisits + w.last ≤ done.length ∧
      result.run.linkReads ≤ result.run.body.childVisits + 2*(w.last-(w.first-1)) ∧
      (∃ prior, prior = old.order.take prior.length ∧
        done = (prior ++ (old.children x ++ [y])) ++
          suffixRows r old x y (w.last-(old.order.idxOf x+1)) (old.order.idxOf x+1) ∧
        CoveredAt old (old.level x) (old.order.idxOf x) prior ∧
        HeadScanTrace succ old x y target w.write prior result.run.body.state) ∧
      (∀ p, afterSizes sizes x (old.parent y) p = (afterRows old x y p).length) ∧
      (∀ v, v ∈ done ↔ ∃ d ≤ target, AtDistance (Dynamic.update true E x y) r v d) ∧
      (∀ v ∈ done, result.run.body.state.tree.level v = some (movedLevel old y target v) ∧
        AtDistance (Dynamic.update true E x y) r v (movedLevel old y target v) ∧
        (v ≠ r → ∃ p, VirtualTree.parent r result.run.body.state.tree v = some p ∧
          Earliest (Dynamic.update true E x y) old.order p v)) := by
  obtain ⟨w,read,depth,positive,beginBound,tailBound,within,write,span⟩ := active_window E r old h x y target begins
  obtain ⟨lead,moved,prior,ran,tailRead,tailRun,post,scanned,frame,trace⟩ :=
    run_post_tail_trace E succ r old h tree rel sizes counts x y target w begins read
  let i := old.order.idxOf x+1
  have index : old.index x = some i := by
    simp [i,h.index x,(active_bounds old x y target begins).1]
  have parentDepth : target-1 = old.level x := by omega
  have leadFuel : i-w.first = old.order.idxOf x-(w.first-1) := by dsimp [i]; omega
  obtain ⟨oldLead,oldMove,_,beforeAgain,_,tailAgain,_,leadingChildren,leadingArcs,_,leadingLinks,tailVisits,tailLinks⟩ :=
    run_through_tail E succ r old h tree rel.model (linked_presence r old tree rel) sizes rel.rows counts x y target w begins read
  have sameLead : lead = oldLead := Option.some.inj (ran.symm.trans beforeAgain)
  subst oldLead
  have sameMove : moved = oldMove := Option.some.inj (tailRun.symm.trans tailAgain)
  subst oldMove
  have rows := edit_rows E r old h tree rel x y target w begins read _ frame.edited post.ready.tree
  let nextSizes := afterSizes sizes x (old.parent y)
  have stored : ∀ p, nextSizes p = (afterRows old x y p).length := fun p =>
    size_formula E r old h x y p target begins sizes counts
  have start := initial_cut E r old h tree x y target w prior lead.body.state moved.body.state begins read post frame rows
  have parents (j : Nat) (lower : i ≤ j) (upper : j < i+(w.last-i)) :
      j < old.order.length ∧ j < w.last ∧ old.level (Relabel.position old.order r j) = old.level x := by
    have iBound : i ≤ w.last := tailBound
    have inParents : j < w.last := by omega
    have inside : j < old.order.length := by omega
    exact ⟨inside,inParents,(span j inside).mp ⟨by omega,by omega⟩⟩
  obtain ⟨rest,done,restRun,cut,sequence,treeFrame,queueFrame,restWrites,noArcs,_,restLinks⟩ := run_remaining E succ r old h nextSizes x y target w
    i (w.last-i) (prior ++ (old.children x ++ [y])) moved.body.state stored begins start (by dsimp [i]; omega) parents
  have lastCut : i+(w.last-i) = w.last := by have b : i ≤ w.last := tailBound; omega
  rw [lastCut] at cut
  have semantics := layer_semantics E r old h x y target w done rest.body.state begins read cut
  let result : LayerResult α :=
    ⟨⟨combine lead.body (combine moved.body rest.body),lead.linkReads+moved.linkReads+rest.linkReads⟩,
      rest.body.state.numbering.next-1⟩
  refine ⟨w,result,done,read,?_,?_,?_,?_,?_,?_,?_,stored,semantics.1,?_⟩
  · simp only [i,nextSizes] at restRun
    simp [runFirstLayer,read,index,parentDepth,leadFuel,ran,i,tailRead,tailRun,restRun,result]
  · simpa only [result,combine] using cut
  · simp [result,cut.ready.written.next]
  · simp [result,combine,leadingArcs,scanned,noArcs]
  · change lead.body.childVisits+(moved.body.childVisits+rest.body.childVisits)+w.last ≤ done.length
    have oldSize := counts x
    have lower := frame.cursor
    have cursor := cursor_before_tail E r old tree x y target w.write prior lead.body.state moved.body.state post frame
    simp only [List.length_append,List.length_cons,List.length_nil] at restWrites
    omega
  · change lead.linkReads+moved.linkReads+rest.linkReads ≤
      lead.body.childVisits+(moved.body.childVisits+rest.body.childVisits)+2*(w.last-(w.first-1))
    dsimp [i] at restLinks
    omega
  · refine ⟨prior,prefix_before_tail E r old tree x y target w.write prior lead.body.state moved.body.state post frame,
      sequence,post.before,?_⟩
    obtain ⟨n,scan,written,fresh,scans,queues⟩ := trace
    change HeadScanTrace succ old x y target w.write prior rest.body.state
    exact ⟨n,scan,written,fresh,by simpa only [treeFrame] using scans,queueFrame.trans queues⟩
  · simpa only [result,combine] using semantics.2

end DynamicLexBFS.OrdinaryBFSFirstLayerExit
