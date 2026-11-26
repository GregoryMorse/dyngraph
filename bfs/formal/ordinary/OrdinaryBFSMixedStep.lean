module
public import OrdinaryBFSInsertionResultState
public import OrdinaryBFSDeletionUpdate

@[expose] public section

set_option autoImplicit false

/-! BFS:18–20,37. Both real update routines transform the same linked
certificate. The list in the view witnesses the logical inverse
numbering; the transition performs the update's existing array edits. -/
namespace DynamicLexBFS.OrdinaryBFSMixedStep
open OrdinaryBFSState OrdinaryBFSFirstLayerTree Completion
open OrdinaryBFSInsertionEntry OrdinaryBFSInsertionResultState
open OrdinaryBFSDeletionCertificate
variable {α : Type} [DecidableEq α]

structure Certificate (α : Type) where
  view : State α
  tree : VirtualTree.State α
  sizes : α → Nat
  ends : Array Nat

structure ValidCertificate (E : α → α → Bool) (r : α) (s : Certificate α) : Prop where
  view : Valid E r s.view
  linked : Linked r s.view s.tree
  cached : ∀ p, s.sizes p = (s.view.children p).length
  endpoints : ∀ k, s.ends[k]? = s.view.ends k

inductive Update (α : Type) where
  | add (x y : α) (succ : α → List α)
  | remove (x y : α) (pred : α → List α)

def graphAfter (E : α → α → Bool) (op : Update α) : α → α → Bool :=
  match op with
  | .add x y _ => Dynamic.update true E x y
  | .remove x y _ => Dynamic.update false E x y

def Inputs (E : α → α → Bool) (r : α) (vertices : List α) (op : Update α) : Prop :=
  match op with
  | .add x y succ =>
    (∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true) ∧
    (∀ v, Reachable (Dynamic.update true E x y) r v → v ∈ vertices)
  | .remove x y pred => ∀ v p, p ∈ pred v ↔ Dynamic.update false E x y p v = true

def Evaluates (r : α) (fuel : Nat) (op : Update α) (before after : Certificate α) : Prop :=
  match op with
  | .add x y succ =>
    (insert succ r before.view before.tree before.sizes before.ends x y fuel = some .unchanged ∧ after = before) ∨
    ∃ out order, insert succ r before.view before.tree before.sizes before.ends x y fuel = some (.repaired out) ∧
      after = ⟨returnedState r out order,out.body.tree,out.sizes,out.exit.ends⟩
  | .remove x y pred =>
    (OrdinaryBFSDeletionUpdate.delete before.view r before.tree before.sizes before.ends x y pred = some .unchanged ∧
      after = before) ∨
    ∃ body boundaries order,
      OrdinaryBFSDeletionUpdate.delete before.view r before.tree before.sizes before.ends x y pred =
        some (.repaired body boundaries) ∧ after = ⟨representedState r body boundaries order,body.tree,body.sizes,boundaries⟩

theorem step_total (E : α → α → Bool) (r : α) (vertices : List α) (before : Certificate α)
    (valid : ValidCertificate E r before) (op : Update α) (input : Inputs E r vertices op) :
    ∃ after, Evaluates r (vertices.length+1) op before after ∧ ValidCertificate (graphAfter E op) r after := by
  cases op with
  | add x y succ =>
    obtain ⟨rows,inUniverse⟩ := input
    rcases insert_preserves_joint_state E succ r before.view valid.view before.tree valid.linked before.sizes
      valid.cached before.ends valid.endpoints x y (vertices.length+1) vertices rows inUniverse (Nat.le_refl _) with
      ⟨same,view,linked⟩ | ⟨out,order,repaired,view,linked,cached,_⟩
    · exact ⟨before,.inl ⟨same,rfl⟩,⟨view,linked,valid.cached,valid.endpoints⟩⟩
    · exact ⟨⟨returnedState r out order,out.body.tree,out.sizes,out.exit.ends⟩,
        .inr ⟨out,order,repaired,rfl⟩,⟨view,linked,cached,fun _ => rfl⟩⟩
  | remove x y pred =>
    rcases OrdinaryBFSDeletionUpdate.delete_correct E r x y before.view valid.view before.tree valid.linked
      before.sizes valid.cached before.ends valid.endpoints pred input with
      ⟨same,view,linked⟩ | ⟨body,boundaries,order,repaired,view,linked,cached,_⟩
    · exact ⟨before,.inl ⟨same,rfl⟩,⟨view,linked,valid.cached,valid.endpoints⟩⟩
    · exact ⟨⟨representedState r body boundaries order,body.tree,body.sizes,boundaries⟩,
        .inr ⟨body,boundaries,order,repaired,rfl⟩,⟨view,linked,cached,fun _ => rfl⟩⟩

end DynamicLexBFS.OrdinaryBFSMixedStep
