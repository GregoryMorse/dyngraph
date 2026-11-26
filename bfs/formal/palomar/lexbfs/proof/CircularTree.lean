module
public import CircularIndexInit
public import VirtualTree

@[expose] public section

/-! Raw tree metadata with indexed circular child and real-root lists.
The reference state occurs only in the refinement predicate and proofs;
the executable state contains no sentinel heap or shadow update. -/
namespace DynamicLexBFS.CircularTree
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  parent : α → Option α
  level : α → Option Nat
  present : α → Bool
  children : CircularIndex.State α α
  roots : CircularIndex.State α α

structure Related (r : α) (state : State α) (reference : VirtualTree.State α) : Prop where
  parent : state.parent = reference.parent
  level : state.level = reference.level
  present : state.present = reference.present
  children : CircularRelation.Related state.children reference.children
  roots : CircularRelation.Related state.roots reference.roots
  childOwners : CircularOwnership.Owns state.children.index state.parent
  rootOwners : CircularOwnership.Owns state.roots.index (VirtualTree.rootParents r reference.rootEdge)

def rootEdge (r : α) (state : State α) (v : α) : Bool :=
  (state.roots.index r v).isSome

omit [DecidableEq α] in
theorem root_edge_eq (r : α) (state : State α) (reference : VirtualTree.State α) (hr : Related r state reference) :
    rootEdge r state = reference.rootEdge := by
  funext v
  have ho := hr.rootOwners r v
  cases hi : state.roots.index r v <;> cases hf : reference.rootEdge v <;>
    simp_all [rootEdge,VirtualTree.rootParents]

def parent (r : α) (state : State α) (v : α) : Option α :=
  match state.parent v with
  | none => none
  | some p => if p = r then if rootEdge r state v then some r else none else some p

def fields (r : α) (state : State α) : AuxFields.State α := ⟨parent r state,state.level⟩

theorem parent_eq (r : α) (state : State α) (reference : VirtualTree.State α) (hr : Related r state reference) :
    parent r state = VirtualTree.parent r reference := by
  funext v
  simp only [parent,VirtualTree.parent,hr.parent,root_edge_eq r state reference hr]
  rfl

theorem fields_eq (r : α) (state : State α) (reference : VirtualTree.State α) (hr : Related r state reference) :
    fields r state = VirtualTree.fields r reference := by
  simp only [fields,VirtualTree.fields,parent_eq r state reference hr,hr.level]

def initial (r : α) : State α × Nat :=
  let main := CircularIndexInit.initOwner CircularIndex.empty r
  let roots := CircularIndexInit.initOwner CircularIndex.empty r
  (⟨fun _ => none,fun v => if v = r then some 0 else none,
    fun v => decide (v = r),main.1,roots.1⟩,main.2+roots.2+5)

theorem initial_refines (r : α) :
    Related r (initial r).1 (VirtualTree.initial r).1 ∧
      (initial r).2 ≤ 4*(VirtualTree.initial r).2 := by
  have hc := CircularIndexInit.init_refines (CircularIndex.empty : CircularIndex.State α α)
    OwnedChildLists.empty (fun _ => none) CircularRelation.empty_related CircularOwnership.empty_owns r
    (by intro v hv; cases hv)
  refine ⟨⟨rfl,rfl,rfl,hc.1,hc.1,hc.2.1,?_⟩,?_⟩
  · exact hc.2.1
  · rw [(VirtualTree.initial_correct_cost r).2]
    change 15 ≤ 4*9
    decide

end DynamicLexBFS.CircularTree
