module
public import OrdinaryBFSSecondLinkStorage
public import OrdinaryBFSSuffixLinkStorage
public import OrdinaryBFSInsertionCost

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Preserve the persistent links through
an entire insertion, including all three possible stopping phases and
the cleanup of indexed scratch in the metered entry point. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionLinkStorage
open OrdinaryBFSFirstLinkStorage OrdinaryBFSSecondLinkStorage OrdinaryBFSSuffixLinkStorage
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSFirstLayerTree OrdinaryBFSNumberingSweep
open OrdinaryBFSState OrdinaryBFSInsertionEntry OrdinaryBFSInsertionFirstExit OrdinaryBFSInsertionSecondExit
open OrdinaryBFSInsertionSuffix OrdinaryBFSIndexedActiveInsertion OrdinaryBFSInsertionCost
variable {α : Type} [DecidableEq α]

theorem active_supported (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (stored : ∀ k, ends[k]? = old.ends k) (x y : α) (target fuel : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (before : TreeSupport r tree) (out : ActiveReturn α)
    (executed : runActive succ r old tree sizes ends x y target fuel = some out) :
    TreeSupport r out.body.tree := by
  let newNode := (tree.level y).isNone
  have newFlag := new_flag r old tree linked y
  obtain ⟨w,first,a,firstDone,read,ranFirst,firstFinish,_,stage⟩ :=
    first_exit_exact E succ r old valid tree linked sizes counts x y target begins (successors y) ends stored newNode newFlag
  have supportedFirst :=
    first_reference_supported E succ r old valid tree linked sizes counts x y target begins before first ranFirst
  by_cases goFirst : a.action = .keepGoing
  · obtain ⟨second,b,done,layer,ranSecond,secondFinish,_,_,_,_,depth,_,_,_,_,_,starts⟩ :=
      second_exit_exact E succ r old valid tree linked sizes counts x y target begins successors
        newNode newFlag w first a firstDone read ranFirst stage goFirst
    have rank : a.first-1 = w.last := by rw [stage.nextRead,Nat.add_sub_cancel]
    have supportedSecond := second_reference_supported E succ r old valid tree linked sizes counts x y target
      begins (successors y) before w first read ranFirst second (rank ▸ ranSecond)
    let ret : LayerReturn α := ⟨second,b⟩
    by_cases goSecond : b.action = .keepGoing
    · have inv := starts goSecond
      have nextDepth : (nextFrame ret).ownerDepth = target+1 := depth
      cases running : runSuffix succ r newNode fuel (nextFrame ret) with
      | none =>
        simp [runActive,read,ranFirst,←show newNode = (tree.level y).isNone from rfl,
          firstFinish,goFirst,ranSecond,secondFinish,goSecond,ret,running] at executed
      | some last =>
        have supported := suffix_reference_supported E succ r old valid x y target w.write newNode begins
          newFlag successors fuel done layer _ (nextFrame ret) inv (by omega) (by omega) supportedSecond last running
        have same : fromLayer last = out := by
          simpa [runActive,read,ranFirst,←show newNode = (tree.level y).isNone from rfl,
            firstFinish,goFirst,ranSecond,secondFinish,goSecond,ret,running] using executed
        rw [←same]
        exact supported
    · have same : fromLayer ret = out := by
        simpa [runActive,read,ranFirst,←show newNode = (tree.level y).isNone from rfl,
          firstFinish,goFirst,ranSecond,secondFinish,goSecond,ret] using executed
      rw [←same]
      exact supportedSecond
  · have same : (⟨first.run.body.state,OrdinaryBFSPostTailRows.afterSizes sizes x (old.parent y),a⟩ :
        ActiveReturn α) = out := by
      simpa [runActive,read,ranFirst,←show newNode = (tree.level y).isNone from rfl,firstFinish,goFirst] using executed
    rw [←same]
    exact supportedFirst

def ReturnedTree (prior : VirtualTree.State α) (result : InsertWork α) : VirtualTree.State α :=
  match result with
  | .unchanged _ => prior
  | .repaired out => out.run.body.tree

theorem insert_metered_supported (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (cached : Numbering α) (positions : cached = fromState old cached.next)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (stored : ∀ k, ends[k]? = old.ends k) (x y : α) (fuel : Nat)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true) (before : TreeSupport r tree)
    (ref : OrdinaryBFSInsertionEntry.Result α)
    (executed : OrdinaryBFSInsertionEntry.insert succ r old tree sizes ends x y fuel = some ref) :
    ∃ result, insertMetered succ r tree cached sizes ends x y fuel = some result ∧
      FinalMatch result ref ∧ TreeSupport r (ReturnedTree tree result) := by
  obtain ⟨raw,ran,related⟩ := insert_indexed_refines E succ r old valid tree linked cached positions
    sizes ends stored x y fuel ref executed
  have matched := finalized_matches raw ref related
  refine ⟨finalize raw,by simp [insertMetered,ran],matched,?_⟩
  cases raw <;> cases ref
  · exact before
  · exact False.elim related
  · exact False.elim related
  · rename_i metered plain
    cases guard : ArxivBFSInsertionGuard.start (guardState old) x y with
    | unchanged => simp [OrdinaryBFSInsertionEntry.insert,guard] at executed
    | missing => simp [OrdinaryBFSInsertionEntry.insert,guard] at executed
    | sweep target =>
      have ranActive : runActive succ r old tree sizes ends x y target fuel = some plain := by
        cases attempt : runActive succ r old tree sizes ends x y target fuel with
        | none => simp [OrdinaryBFSInsertionEntry.insert,guard,attempt] at executed
        | some returned =>
          have same : returned = plain := by simpa [OrdinaryBFSInsertionEntry.insert,guard,attempt] using executed
          rw [←same]
      have supported := active_supported E succ r old valid tree linked sizes counts ends stored x y target fuel
        guard successors before plain ranActive
      have exactTree : (releaseScratch metered).run.body.tree = plain.body.tree := matched.tree
      change TreeSupport r (releaseScratch metered).run.body.tree
      rw [exactTree]
      exact supported

end DynamicLexBFS.OrdinaryBFSInsertionLinkStorage
