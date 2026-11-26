module
public import OrdinaryBFSPreTail

@[expose] public section

set_option autoImplicit false

/-! BFS:21–24. The actual parent-loop segment before reaching the tail
reads the next parent from the maintained inverse numbering and invokes
the live dispatcher for its child chain. All these dispatches are fast. -/
namespace DynamicLexBFS.OrdinaryBFSPreTailLoop
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSInsertionWindow OrdinaryBFSParentEntry
open OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSLiveChildChain OrdinaryBFSLiveParent
open OrdinaryBFSPreTail OrdinaryBFSInsertionQueues
variable {α : Type} [DecidableEq α]

def runRange (succ : α → List α) (r : α) (lvl : Nat) (sizes : α → Nat) :
    Nat → Nat → OrdinaryBFSParentBody.State α → Option (CursorResult α)
  | 0, _, s => some ⟨⟨s,0,0,0⟩,0⟩
  | fuel+1, i, s => do
    let owner ← s.numbering.read (i+1)
    let first ← runLiveParent succ r owner (lvl+1) s (sizes owner)
    let tail ← runRange succ r lvl sizes fuel (i+1) first.body.state
    return ⟨combine first.body tail.body,first.linkReads + tail.linkReads⟩

structure Unchanged (s t : OrdinaryBFSParentBody.State α) : Prop where
  tree : t.tree = s.tree
  queues : t.queues = s.queues
  read : t.numbering.read = s.numbering.read
  index : t.numbering.index = s.numbering.index

theorem run_range (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (valid : Valid E r old) (baseNext lvl : Nat)
    (sizes : α → Nat) (fuel i : Nat) (s : OrdinaryBFSParentBody.State α) (done : List α)
    (ready : Ready r (fromState old baseNext) done s) (covered : CoveredAt old lvl i done)
    (index : s.numbering.index = old.index) (inverse : s.numbering.read = (fromState old baseNext).read)
    (rows : ∀ p, ChildRow r s.tree p (old.children p)) (counts : ∀ p, sizes p = (old.children p).length)
    (range : ∀ j, i ≤ j → j < i+fuel → j < old.order.length ∧
      old.level (Relabel.position old.order r j) = lvl ∧ s.queues.here (Relabel.position old.order r j) = none) :
    ∃ out nextDone, runRange succ r lvl sizes fuel i s = some out ∧
      Ready r (fromState old baseNext) nextDone out.body.state ∧ CoveredAt old lvl (i+fuel) nextDone ∧
      Unchanged s out.body.state ∧ out.body.childVisits = 0 ∧ out.body.adjacencyVisits = 0 ∧
      out.body.treeUnits = 0 ∧ out.linkReads ≤ fuel := by
  induction fuel generalizing i s done with
  | zero =>
    exact ⟨⟨⟨s,0,0,0⟩,0⟩,done,rfl,ready,by simpa using covered,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,Nat.le_refl 0⟩
  | succ fuel ih =>
    obtain ⟨inBounds,depth,empty⟩ := range i (Nat.le_refl _) (by omega)
    let owner := Relabel.position old.order r i
    have member : owner ∈ old.order := Relabel.position_mem old.order r i inBounds
    have rank : old.order.idxOf owner = i := ActualDistances.position_index old.order r valid.view.bfs.2.1 i inBounds
    have knownIndex : (fromState old baseNext).index owner = some (i+1) := by
      simp [fromState,valid.index owner,member,rank]
    have readOwner : s.numbering.read (i+1) = some owner := by
      rw [inverse]
      exact ((base_inverse E r old valid baseNext).1 owner _ knownIndex).2
    have coverage : CoveredAt old lvl (old.order.idxOf owner) done := by simpa only [rank] using covered
    obtain ⟨first,after,next⟩ := skip_unchanged_parent E succ r old valid baseNext s owner lvl (sizes owner)
      done ready member depth coverage index empty (rows owner) (counts owner)
    let t := {s with numbering := advance s.numbering (sizes owner)}
    have startTail : CoveredAt old lvl (i+1) (done ++ old.children owner) := by simpa only [rank] using next
    have tailRange (j : Nat) (lower : i+1 ≤ j) (upper : j < i+1+fuel) :
        j < old.order.length ∧ old.level (Relabel.position old.order r j) = lvl ∧
          t.queues.here (Relabel.position old.order r j) = none := range j (by omega) (by omega)
    obtain ⟨last,finish,tail,complete,lastCut,unchanged,children,arcs,units,credit⟩ :=
      ih (i+1) t (done ++ old.children owner) after startTail index inverse rows tailRange
    refine ⟨⟨last.body,guardReads s owner (sizes owner)+last.linkReads⟩,finish,?_,complete,?_,
      ⟨unchanged.tree,unchanged.queues,unchanged.read,unchanged.index⟩,children,arcs,units,?_⟩
    · simp [runRange,readOwner,first,tail,t,combine]
    · have same : i+1+fuel = i+(fuel+1) := by omega
      exact same ▸ lastCut
    · have cheap : guardReads s owner (sizes owner) ≤ 1 := by unfold guardReads; split <;> omega
      change guardReads s owner (sizes owner) + last.linkReads ≤ fuel+1
      omega

theorem run_to_tail (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (valid : Valid E r old) (tree : VirtualTree.State α)
    (physical : VirtualTree.Model r tree) (presence : ∀ v, tree.present v = true ↔ v ∈ old.order)
    (sizes : α → Nat) (rows : ∀ p, ChildRow r tree p (old.children p)) (counts : ∀ p, sizes p = (old.children p).length)
    (x y : α) (target : Nat) (w : Window)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) :
    let start := startBody old tree w.write x y
    let i := w.first-1
    let fuel := old.order.idxOf x-i
    ∃ out done, runRange succ r (old.level x) sizes fuel i start = some out ∧
      Ready r (fromState old w.write) done out.body.state ∧ CoveredAt old (old.level x) (old.order.idxOf x) done ∧
      Unchanged start out.body.state ∧ out.body.state.numbering.read (old.order.idxOf x+1) = some x ∧
      out.body.childVisits = 0 ∧ out.body.adjacencyVisits = 0 ∧ out.body.treeUnits = 0 ∧ out.linkReads ≤ fuel := by
  obtain ⟨u,readU,_,positive,ordering,tailBound,within,write,span⟩ := active_window E r old valid x y target begins
  have same : u = w := Option.some.inj (readU.symm.trans read)
  subst u
  let s := startBody old tree w.write x y
  let i := w.first-1
  let fuel := old.order.idxOf x-i
  have endpoint : i+fuel = old.order.idxOf x := by dsimp [i,fuel]; omega
  have ready : Ready r (fromState old w.write) (old.order.take w.last) s := by
    simpa only [s,write] using start_ready E r old tree valid physical presence w.last (by omega) within x y
  have range (j : Nat) (lower : i ≤ j) (upper : j < i+fuel) :
      j < old.order.length ∧ old.level (Relabel.position old.order r j) = old.level x ∧
        s.queues.here (Relabel.position old.order r j) = none := by
    have jEarlier : j < old.order.idxOf x := by simpa only [endpoint] using upper
    have bound : j < old.order.length := by omega
    have lo : w.first ≤ j+1 := by dsimp [i] at lower; omega
    have depth := (span j bound).mp ⟨lo,by omega⟩
    have diff : Relabel.position old.order r j ≠ x := by
      intro eq
      have rank := ActualDistances.position_index old.order r valid.view.bfs.2.1 j bound
      rw [eq] at rank
      omega
    exact ⟨bound,depth,by simp [s,startBody,OrdinaryBFSInsertionQueues.start,setRow,diff]⟩
  obtain ⟨out,done,ran,after,covered,unchanged,children,arcs,units,credit⟩ :=
    run_range E succ r old valid w.write (old.level x) sizes fuel i s (old.order.take w.last) ready
      (first_cut E r old valid x y target w begins read) rfl rfl rows counts range
  obtain ⟨d,known,_,_⟩ := ArxivBFSInsertionGuard.started_level (guardState old) x y target begins
  have tailMem : x ∈ old.order := by by_cases mem : x ∈ old.order <;> simp [guardState,mem] at known ⊢
  have positioned : (fromState old w.write).index x = some (old.order.idxOf x+1) := by simp [fromState,valid.index x,tailMem]
  have tailRead : out.body.state.numbering.read (old.order.idxOf x+1) = some x := by
    rw [unchanged.read]
    exact ((base_inverse E r old valid w.write).1 x _ positioned).2
  exact ⟨out,done,ran,after,by simpa only [endpoint] using covered,unchanged,tailRead,children,arcs,units,credit⟩

end DynamicLexBFS.OrdinaryBFSPreTailLoop
