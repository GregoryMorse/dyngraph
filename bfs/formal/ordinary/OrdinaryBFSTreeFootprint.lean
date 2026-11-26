module
public import OrdinaryBFSIndexedTreeAccess

@[expose] public section

set_option autoImplicit false

/-! BFS:37. Compose the actual linked-tree write addresses. The lists
below are proof witnesses and occupy no additional algorithm records. -/
namespace DynamicLexBFS.OrdinaryBFSTreeFootprint
open OrdinaryBFSTreeAddressFrame OrdinaryBFSIndexedTreeAccess OrdinaryBFSIndexedEmission
open OrdinaryBFSDeletionArmCharge OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionCleanupCharge
variable {α : Type}

structure Writes (α : Type) where
  links : TreeWrites α
  fields : List α

def Writes.empty : Writes α := ⟨emptyWrites,[]⟩

def Writes.append (left right : Writes α) : Writes α :=
  ⟨left.links.thenAppend right.links,left.fields ++ right.fields⟩

def Outside (before after : VirtualTree.State α) (written : Writes α) : Prop :=
  LinksOutside before.children after.children written.links.children ∧
  LinksOutside before.roots after.roots written.links.roots ∧
  ∀ v ∉ written.fields, after.parent v = before.parent v ∧ after.rootEdge v = before.rootEdge v ∧
    after.present v = before.present v ∧ after.level v = before.level v

theorem outside_refl (tree : VirtualTree.State α) : Outside tree tree Writes.empty :=
  ⟨links_refl _,links_refl _,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩

theorem outside_compose (before middle after : VirtualTree.State α) (a b : Writes α)
    (first : Outside before middle a) (second : Outside middle after b) : Outside before after (a.append b) := by
  refine ⟨links_trans _ _ _ _ _ first.1 second.1,links_trans _ _ _ _ _ first.2.1 second.2.1,?_⟩
  intro v outside
  obtain ⟨parent₁,root₁,present₁,level₁⟩ := first.2.2 v (fun mem => outside (List.mem_append_left _ mem))
  obtain ⟨parent₂,root₂,present₂,level₂⟩ := second.2.2 v (fun mem => outside (List.mem_append_right _ mem))
  exact ⟨parent₂.trans parent₁,root₂.trans root₁,present₂.trans present₁,level₂.trans level₁⟩

theorem outside_one (before after : VirtualTree.State α) (v : α) (links : TreeWrites α)
    (fit : InitializeOutside before after v links) : Outside before after ⟨links,[v]⟩ :=
  ⟨fit.1,fit.2.1,fun w outside => fit.2.2 w (by simpa using outside)⟩

variable [DecidableEq α]

def emissionAddresses (r owner v : α) (s : IndexedBody α) : Writes α :=
  ⟨emissionWrites r owner v s.tree (s.queues.here.table.seen (owner,v)) (s.queues.monitor v),[v]⟩

def cleanupAddresses (r : α) (s : Body α) (v : α) : Writes α :=
  let middle := (VirtualPrepare.prepare r s.tree v).1
  (Writes.mk (prepareWrites r s.tree v) [v]).append ⟨⟨removed middle.children r v,[]⟩,[v]⟩

/-- Each address list is built in the heap on which its primitive runs. -/
inductive Trace : VirtualTree.State α → VirtualTree.State α → Writes α → Prop where
  | idle (s : VirtualTree.State α) : Trace s s Writes.empty
  | emit (succ : α → List α) (r owner v : α) (level : Nat) (s : IndexedBody α) (out : IndexedEmission α)
      (ran : emitIndexed succ r owner v level s = some out) :
      Trace s.tree out.body.tree (emissionAddresses r owner v s)
  | level (s : VirtualTree.State α) (v : α) (depth : Nat) :
      Trace s (VirtualLevels.setLevel s v depth).1 ⟨emptyWrites,[v]⟩
  | offer (r owner v : α) (depth : Nat) (s out : Body α) (ready : s.excluded v = false)
      (moves : VirtualTree.parent r s.tree v ≠ some owner)
      (ran : (offerCounted r owner depth s v).1 = some out) :
      Trace s.tree out.tree ⟨reparentWrites r s.tree owner v,[v]⟩
  | detach (r : α) (s : VirtualTree.State α) (p v : α) :
      Trace s (VirtualEdges.removeEdge r s p v).1 ⟨detachWrites r s p v,[v]⟩
  | erase (r : α) (s : Body α) (v : α) : Trace s.tree (eraseCounted r s v).1.tree (cleanupAddresses r s v)
  | join {s t u a b} (first : Trace s t a) (last : Trace t u b) : Trace s u (a.append b)

theorem Trace.frame {s t : VirtualTree.State α} {writes : Writes α} (h : Trace s t writes) : Outside s t writes := by
  induction h with
  | idle s => exact outside_refl s
  | emit succ r owner v depth s out ran => exact outside_one _ _ _ _ (indexed_emit_frame succ r owner v depth s out ran).1
  | level s v depth => exact outside_one _ _ _ _ (level_frame s v depth)
  | offer r owner v depth s out ready moves ran =>
    exact outside_one _ _ _ _ (indexed_offer_move_frame r owner v depth s out ready moves ran).1
  | detach r s p v =>
    have edge := (detach_frame r s p v).1
    apply outside_one
    refine ⟨edge.1,edge.2.1,?_⟩
    intro w away
    obtain ⟨parent,root⟩ := edge.2.2.1 w away
    exact ⟨parent,root,congrFun edge.2.2.2.1 w,congrFun edge.2.2.2.2 w⟩
  | erase r s v =>
    let mid := (VirtualPrepare.prepare r s.tree v).1
    let links := removed mid.children r v
    have rest : InitializeOutside mid (VirtualNodeRemoval.removeNode r mid v).1 v ⟨links,[]⟩ := by
      refine ⟨remove_frame mid.children r v,links_refl _,?_⟩
      intro w different
      simp [VirtualNodeRemoval.removeNode,VirtualTree.writeFlag,OwnedChildOwners.writeParent,different]
    exact outside_compose _ mid _ _ _ (outside_one _ _ _ _ (prepare_frame r s.tree v).1) (outside_one _ _ _ _ rest)
  | join _ _ first last => exact outside_compose _ _ _ _ _ first last

end DynamicLexBFS.OrdinaryBFSTreeFootprint
