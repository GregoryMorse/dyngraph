module
public import OrdinaryBFSDeletionRepairWindow

@[expose] public section

set_option autoImplicit false

/-! BFS:26–28. Execute the first repair window from the actual guarded
deletion entry, using the prescan flags and the physically detached
tree. Both absence and non-tree deletion take the inert return. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionFirstWindow
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSDeletionEntry
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionTraversal OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionFlagPartition OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionRepairState
open OrdinaryBFSDeletionRepairWindow OrdinaryBFSNumberingSweep ArxivBFSBridge
variable {α : Type} [DecidableEq α]

def initialBody (start : Active α) : Body α :=
  ⟨start.tree,start.sizes,start.numbering,fun _ => false,start.scan.unreachable⟩

inductive FirstResult (α : Type) where
  | unchanged
  | running : Active α → Result α → FirstResult α

def firstRepair (old : State α) (r : α) (tree : VirtualTree.State α)
    (sizes : α → Nat) (x y : α) (pred : α → List α) : Option (FirstResult α) := do
  match ← prepare old r tree sizes x y pred with
  | .unchanged => return .unchanged
  | .repair start =>
    let visited ← runWindow r start.depth start.scan
      (start.window.last+1-start.window.first) start.window.first (initialBody start)
    return .running start visited

theorem subtree_present (E : α → α → Bool) (r x y v : α) (old : State α)
    (valid : Valid E r old) (edge : old.parent y = some x) (inside : Below old.parent y v) :
    v ∈ old.order := by
  cases inside with
  | start => exact parent_member E r old valid x y edge
  | child _ selected => exact parent_member E r old valid _ _ selected

theorem first_repair (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true) :
    (firstRepair old r tree sizes x y pred = some .unchanged ∧
      Valid (Dynamic.update false E x y) r old ∧ Linked r old tree) ∨
    (∃ start after, firstRepair old r tree sizes x y pred = some (.running start after) ∧
      old.parent y = some x ∧ TreeReady r after.body ∧
      after.body.tree.present = tree.present ∧
      after.body.numbering = emit start.numbering after.written ∧
      Pending start.scan after.body ∧
      ∀ v, after.body.excluded v = true ↔ v ∈ after.written ∧ Below old.parent y v) := by
  by_cases isTree : old.parent y = some x
  · obtain ⟨start,prepared,scanned,model,correct,_,_,preserved,_,positive,ordered,within,next,numbering⟩ :=
      active_guard E r x y old valid tree linked sizes counts pred rows isTree
    obtain ⟨_,hasScan,exactCandidates,_,_,_⟩ :=
      linked_scan_correct E r x y old valid tree linked sizes counts isTree pred rows
    have spec : ∀ a b, b ∈ start.scan.candidates a ↔
        Below old.parent y b ∧ a ∈ pred b ∧ a ≠ b ∧ old.parent a ≠ none := by
      rw [Option.some.inj (scanned.symm.trans hasScan)]
      exact exactCandidates
    have partition := (linked_scan_partition E r x y old valid tree linked sizes counts isTree pred rows
      start.scan scanned).1
    let limit := start.window.last + 1 - start.window.first
    let body := initialBody start
    have initial : TreeReady r body := ⟨model,correct⟩
    have pending : Pending start.scan body := by intro v; simp [body,initialBody]
    have yNotRoot : y ≠ r := by
      intro same
      rw [same,valid.view.root_parent] at isTree
      cases isTree
    have offered (p v : α) (target : v ∈ start.scan.candidates p) :
        v ≠ r ∧ p ≠ v ∧ body.tree.present v = true := by
      obtain ⟨inside,_,different,_⟩ := (spec p v).1 target
      refine ⟨fun same => root_outside E r y old valid yNotRoot (same ▸ inside),different,?_⟩
      change start.tree.present v = true
      rw [preserved]
      exact (linked_presence r old tree linked v).2 (subtree_present E r x y v old valid isTree inside)
    have available (j : Nat) (lower : start.window.first ≤ j) (upper : j < start.window.first + limit) :
        ∃ owner, body.numbering.read j = some owner ∧ body.tree.present owner = true := by
      have nonzero : j ≠ 0 := by omega
      have inBounds : j-1 < old.order.length := by dsimp [limit] at upper; omega
      let owner := old.order[j-1]
      refine ⟨owner,?_,?_⟩
      · change start.numbering.read j = some owner
        rw [numbering]
        simp [fromState,nonzero,List.getElem?_eq_getElem inBounds,owner]
      · change start.tree.present owner = true
        rw [preserved]
        exact (linked_presence r old tree linked owner).2 (List.getElem_mem inBounds)
    have before : start.window.first + limit ≤ body.numbering.next := by
      change start.window.first + limit ≤ start.numbering.next
      rw [numbering]
      change start.window.first + limit ≤ start.window.write
      dsimp [limit]
      omega
    obtain ⟨after,finished,newReady,domain,numbers,remaining,excluded⟩ :=
      run_window r start.depth start.scan (Below old.parent y) partition
        (fun a b h => ((spec a b).1 h).1) limit start.window.first body initial pending offered available before
    refine .inr ⟨start,after,?_,isTree,newReady,domain.trans preserved,numbers,remaining,?_⟩
    · simp [firstRepair,prepared,show runWindow r start.depth start.scan
        (start.window.last+1-start.window.first) start.window.first (initialBody start) = some after from finished]
    · intro v
      rw [excluded]
      simp [body,initialBody]
  · obtain ⟨unchanged,correct,representation⟩ := absent_guard E r x y old valid tree linked sizes pred isTree
    exact .inl ⟨by simp [firstRepair,unchanged],correct,representation⟩

end DynamicLexBFS.OrdinaryBFSDeletionFirstWindow
