module
public import OrdinaryBFSVirtualTreeStorage
public import OrdinaryBFSIndexedFirstLayer

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. The first insertion sweep makes just
the distinguished tail's child edit. The surrounding ranges preserve the
tree, and the indexed result is the result of that same sweep. -/
namespace DynamicLexBFS.OrdinaryBFSFirstLinkStorage
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSState OrdinaryBFSInsertionWindow
open OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric OrdinaryBFSPostTail OrdinaryBFSPostTailRows OrdinaryBFSAfterTailCut
open OrdinaryBFSRemainingLayer OrdinaryBFSFirstLayerExit OrdinaryBFSNumberingSweep OrdinaryBFSPreTail
open OrdinaryBFSLiveChildChain OrdinaryBFSIndexedFirstLayer OrdinaryBFSIndexedInsertionRuns
variable {α : Type} [DecidableEq α]

theorem first_reference_supported (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (before : TreeSupport r tree) (out : LayerResult α)
    (executed : runFirstLayer succ r old tree sizes x y target = some out) :
    TreeSupport r out.run.body.state.tree := by
  obtain ⟨w,read,depth,_,_,tailBound,_,_,span⟩ := active_window E r old valid x y target begins
  obtain ⟨lead,moved,prior,ran,tailRead,tailRun,post,_,frame,_⟩ :=
    run_post_tail_trace E succ r old valid tree rel sizes counts x y target w begins read
  have away := head_nonroot E r old tree valid rel x y target begins
  have changed : TreeSupport r moved.body.state.tree := by
    rw [frame.edited]
    exact child_edit_supported r tree x y target true false rel.model away before
  let i := old.order.idxOf x+1
  have index : old.index x = some i := by
    simp [i,valid.index x,(active_bounds old x y target begins).1]
  have parentDepth : target-1 = old.level x := by omega
  have leadFuel : i-w.first = old.order.idxOf x-(w.first-1) := by dsimp [i]; omega
  let nextSizes := afterSizes sizes x (old.parent y)
  have stored : ∀ p, nextSizes p = (afterRows old x y p).length := fun p =>
    size_formula E r old valid x y p target begins sizes counts
  have rows := edit_rows E r old valid tree rel x y target w begins read _ frame.edited post.ready.tree
  have start := initial_cut E r old valid tree x y target w prior lead.body.state moved.body.state begins read post frame rows
  have parents (j : Nat) (lower : i ≤ j) (upper : j < i+(w.last-i)) :
      j < old.order.length ∧ j < w.last ∧ old.level (Relabel.position old.order r j) = old.level x := by
    have iBound : i ≤ w.last := tailBound
    have inParents : j < w.last := by omega
    have inside : j < old.order.length := by omega
    exact ⟨inside,inParents,(span j inside).mp ⟨by omega,by omega⟩⟩
  obtain ⟨rest,_,restRun,_,_,treeFrame,_⟩ := run_remaining E succ r old valid nextSizes x y target w
    i (w.last-i) (prior ++ (old.children x ++ [y])) moved.body.state stored begins start (by dsimp [i]; omega) parents
  let result : LayerResult α := ⟨⟨combine lead.body (combine moved.body rest.body),
    lead.linkReads+moved.linkReads+rest.linkReads⟩,rest.body.state.numbering.next-1⟩
  have exactRun : runFirstLayer succ r old tree sizes x y target = some result := by
    simp only [i,nextSizes] at restRun
    simp [runFirstLayer,read,index,parentDepth,leadFuel,ran,i,tailRead,tailRun,restRun,result]
  have same : result = out := Option.some.inj (exactRun.symm.trans executed)
  rw [←same]
  change TreeSupport r rest.body.state.tree
  rw [treeFrame]
  exact changed

theorem first_indexed_supported (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (cached : Numbering α) (stored : cached = fromState old cached.next)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k)
    (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (before : TreeSupport r tree) :
    ∃ out run, runFirstLayer succ r old tree sizes x y target = some out ∧
      firstIndexed succ r tree cached sizes ends x y target = some run ∧
      Matches run.run out.run.body ∧ TreeSupport r run.run.body.tree := by
  obtain ⟨w,out,_,interval,reference,_⟩ :=
    run_first_layer E succ r old valid tree rel sizes counts x y target begins
  have position : old.index x = some (old.order.idxOf x+1) := by
    simp [valid.index x,(active_bounds old x y target begins).1]
  have parent : VirtualTree.parent r tree y = old.parent y :=
    congrArg (fun f : AuxFields.State α => f.parent y) (linked_fields E r old tree valid rel)
  obtain ⟨run,ran,matched,_⟩ := first_refines succ r old tree cached stored sizes ends endsSpec x y target
    parent w interval _ position out reference
  refine ⟨out,run,reference,ran,matched,?_⟩
  rw [matched.model.tree]
  exact first_reference_supported E succ r old valid tree rel sizes counts x y target begins before out reference

end DynamicLexBFS.OrdinaryBFSFirstLinkStorage
