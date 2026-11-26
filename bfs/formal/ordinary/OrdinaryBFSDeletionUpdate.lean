module
public import OrdinaryBFSDeletionCertificate

@[expose] public section

set_option autoImplicit false

/-! BFS:26–29 and S06.deletion. The actual guarded deletion, linked
prescan, cut, repair, boundary sealing, and reverse cleanup compose into
a total ordinary BFS certificate update. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionUpdate
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSDeletionEntry
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionControl OrdinaryBFSDeletionFirstControl
open OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionLoopEntry OrdinaryBFSDeletionLoop
open OrdinaryBFSDeletionBoundary OrdinaryBFSDeletionCleanupRun OrdinaryBFSDeletionCleanupEntry
open OrdinaryBFSDeletionCertificate OrdinaryBFSNumberingSweep
open ArxivBFSBridge
variable {α : Type} [DecidableEq α]

inductive Returned (α : Type) where
  | unchanged
  | repaired (body : Body α) (ends : Array Nat)

def delete (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (ends : Array Nat) (x y : α) (pred : α → List α) : Option (Returned α) := do
  match ← prepare old r tree sizes x y pred with
  | .unchanged => return .unchanged
  | .repair start =>
    let sweep := initialSweep start ends
    let final ← runRepair r start.scan (remaining sweep+1) sweep
    let boundaries := sealEnds final
    let body := cleanup r start.scan.reverseLog final.body
    return .repaired body boundaries

theorem delete_correct (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true) :
    (delete old r tree sizes ends x y pred = some .unchanged ∧
      Valid (Dynamic.update false E x y) r old ∧ Linked r old tree) ∨
    (∃ body boundaries done,
      delete old r tree sizes ends x y pred = some (.repaired body boundaries) ∧
      let view := representedState r body boundaries done
      Valid (Dynamic.update false E x y) r view ∧ Linked r view body.tree ∧
      (∀ p, body.sizes p = (view.children p).length) ∧
      (∀ i, 0 < i → body.numbering.read i = done[i-1]?)) := by
  by_cases edge : old.parent y = some x
  · obtain ⟨start,final,done,depth,entered,scanned,returned,_,stopped⟩ := tree_deletion_repair_total E r x y old
      valid tree linked sizes counts pred edges edge ends endsSpec
    obtain ⟨canonical,expected,_,facts⟩ := first_guard_facts E r x y old valid tree linked sizes counts pred edges edge
    have same := Entry.repair.inj (Option.some.inj (entered.symm.trans expected))
    subst canonical
    have stored : StoppedInvariant (Dynamic.update false E x y) r y old tree start.scan
        (fromState old start.window.write) final done depth := by
      rw [←facts.numbering]
      exact stopped
    obtain ⟨residue,fields,rows⟩ := terminal_cleanup E r x y old valid tree linked sizes counts pred edges
      edge start.scan scanned start.window.write final done depth stored
    let body := cleanup r start.scan.reverseLog final.body
    refine .inr ⟨body,sealEnds final,done,?_,?_⟩
    · simp [delete,entered,returned,body]
    · exact cleaned_certificate _ r y old tree start.scan start.numbering final done depth stopped body residue fields rows
  · obtain ⟨guard,correct,physical⟩ := absent_guard E r x y old valid tree linked sizes pred edge
    exact .inl ⟨by simp [delete,guard],correct,physical⟩

end DynamicLexBFS.OrdinaryBFSDeletionUpdate
