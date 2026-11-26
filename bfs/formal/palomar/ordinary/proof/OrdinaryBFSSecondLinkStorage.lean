module
public import OrdinaryBFSWriteLinkStorage
public import OrdinaryBFSFirstLinkStorage
public import OrdinaryBFSSecondComplete
public import OrdinaryBFSIndexedSecondLayer

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. In the second insertion sweep, the
head's exact trace joins the unchanged surrounding ranges. Apply it to
the counted reference and use the refinement for the indexed result. -/
namespace DynamicLexBFS.OrdinaryBFSSecondLinkStorage
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSWriteLinkStorage OrdinaryBFSFirstLinkStorage
open OrdinaryBFSState OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep OrdinaryBFSFirstLayerTree
open OrdinaryBFSFirstLayerExit OrdinaryBFSPostTailRows OrdinaryBFSSecondComplete OrdinaryBFSSecondWindow
open OrdinaryBFSCountedSecond OrdinaryBFSCountedParent OrdinaryBFSInsertionQueues
open OrdinaryBFSIndexedSecondLayer OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionRuns
variable {α : Type} [DecidableEq α]

theorem second_reference_supported (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ v, v ∈ succ y ↔ Dynamic.update true E x y y v = true)
    (before : TreeSupport r tree) (w : Window) (first : LayerResult α)
    (interval : window old r x target = some w)
    (prior : runFirstLayer succ r old tree sizes x y target = some first)
    (out : CountedCursor α)
    (executed : runCountedSecond succ r y target w.last first (afterSizes sizes x (old.parent y)) = some out) :
    TreeSupport r out.cursor.body.state.tree := by
  obtain ⟨u,f,done,checked,found,ran,_,_,finished,_,_,_,_,_,_,_,_,_,_,_,observed⟩ :=
    counted_second_complete E succ r old valid tree rel sizes counts x y target begins successors
  have sameWindow : u = w := Option.some.inj (found.symm.trans interval)
  have sameFirst : f = first := Option.some.inj (ran.symm.trans prior)
  subst u
  subst f
  have sameOut : checked = out := Option.some.inj (finished.symm.trans executed)
  subst checked
  obtain ⟨lead,scanExit,leadTree,_,finalTree,_,_,edits,_⟩ := observed
  have firstSupported := first_reference_supported E succ r old valid tree rel sizes counts x y target begins before first prior
  have leadSupported : TreeSupport r lead.tree := by rw [leadTree]; exact firstSupported
  have throughHead := trace_supported succ r y (target+1) (fromState old w.write) _ _ _ _ edits leadSupported
  rw [finalTree] at throughHead
  exact throughHead

theorem second_indexed_supported (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ v, v ∈ succ y ↔ Dynamic.update true E x y y v = true)
    (before : TreeSupport r tree) (w : Window) (first : LayerResult α)
    (interval : window old r x target = some w)
    (prior : runFirstLayer succ r old tree sizes x y target = some first)
    (s : IndexedBody α) (model : BodyMatch s (rotateState first.run.body.state))
    (marked : Marked (rotateState first.run.body.state).queues) (out : CountedCursor α)
    (executed : runCountedSecond succ r y target w.last first (afterSizes sizes x (old.parent y)) = some out) :
    ∃ run, secondIndexed succ r y target w.last first.last s (afterSizes sizes x (old.parent y)) = some run ∧
      Matches run out.cursor.body ∧ TreeSupport r run.body.tree := by
  obtain ⟨run,_,ran,_,matched,_⟩ := second_refines succ r y target w.last first s model marked _ out executed
  refine ⟨run,ran,matched,?_⟩
  rw [matched.model.tree]
  exact second_reference_supported E succ r old valid tree rel sizes counts x y target
    begins successors before w first interval prior out executed

end DynamicLexBFS.OrdinaryBFSSecondLinkStorage
