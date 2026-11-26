module

public import LNF.Reducible.SourceDeletionPredecessorReads

public section

/-! Real semantic labels, with the actual native enumeration retained. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def RealNodeValues (label : N → Int) (root : N) (values : List Value) : Prop :=
  ∀ value ∈ values, ∃ node : N, value = .integer (label node) ∧ node ≠ root

theorem realNodeValues_encoded {label : N → Int} {root : N} {nodes : List N}
    (real : ∀ node ∈ nodes, node ≠ root) : RealNodeValues label root (encodeNodes label nodes) := by
  intro value member
  obtain ⟨node,belongs,equal⟩ := List.mem_map.mp member
  exact ⟨node,equal.symm,real node belongs⟩

theorem realNodeValues_decoded {label : N → Int} {root : N} {values : List Value}
    (domain : RealNodeValues label root values) :
    ∃ nodes : List N, values = encodeNodes label nodes ∧ ∀ node ∈ nodes, node ≠ root := by
  induction values with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons value rest ih =>
    obtain ⟨node,equal,real⟩ := domain value (by simp)
    obtain ⟨nodes,encoded,remaining⟩ := ih (fun current member => domain current (List.mem_cons_of_mem value member))
    exact ⟨node::nodes,by simp [encodeNodes,equal,encoded,encodeNodes] ,by
      intro current member
      rcases List.mem_cons.mp member with same | later
      · simpa only [same] using real
      · exact remaining current later⟩

theorem sourceNativeGraphSetRun_realNodeValues {before after : Heap} {address : Nat}
    {label : N → Int} {root : N} {values : List Value} {method : NativeGraphSetMethod} {value : Int}
    (typed : before address = some (.set values)) (domain : RealNodeValues label root values)
    (addedReal : method = .add → ∃ node : N, value = label node ∧ node ≠ root)
    (run : SourceNativeGraphSetRun method before (.reference address) value after) :
    ∃ next : List Value, after address = some (.set next) ∧ RealNodeValues label root next := by
  obtain ⟨actual,previous,current,reference,beforeType,afterType,previousUnique,currentUnique,membership⟩ := sourceNativeGraphSetRun_membership run
  have same : address = actual := Value.reference.inj reference
  subst actual
  have encoded : previous.map Value.integer = values := Object.set.inj (Option.some.inj (beforeType.symm.trans typed))
  refine ⟨current.map Value.integer,afterType,?_⟩
  intro raw member
  obtain ⟨integer,belongs,equal⟩ := List.mem_map.mp member
  subst raw
  have rule := (membership integer).mp belongs
  by_cases add : method = .add
  · rw [if_pos add] at rule
    rcases rule with same | old
    · obtain ⟨node,labelled,real⟩ := addedReal add
      exact ⟨node,by rw [same,labelled],real⟩
    · exact domain _ (by rw [← encoded]; exact List.mem_map.mpr ⟨integer,old,rfl⟩)
  · rw [if_neg add] at rule
    exact domain _ (by rw [← encoded]; exact List.mem_map.mpr ⟨integer,rule.2,rfl⟩)

theorem sourceNativeGraphSetRun_realNodeSubset {before after : Heap} {address : Nat}
    {label : N → Int} {root : N} {nodes : List N} {method : NativeGraphSetMethod} {value : Int}
    (typed : before address = some (.set (encodeNodes label nodes)))
    (real : ∀ node ∈ nodes, node ≠ root) (noAdd : method ≠ .add)
    (run : SourceNativeGraphSetRun method before (.reference address) value after) :
    ∃ next : List N, after address = some (.set (encodeNodes label next)) ∧
      (∀ node ∈ next, node ≠ root) ∧ (∀ node ∈ next, label node ∈ nodes.map label) := by
  obtain ⟨values,afterType,domain⟩ := sourceNativeGraphSetRun_realNodeValues typed (realNodeValues_encoded real) (fun add => False.elim (noAdd add)) run
  obtain ⟨next,encoded,realNext⟩ := realNodeValues_decoded domain
  refine ⟨next,by simpa only [encoded] using afterType,realNext,?_⟩
  obtain ⟨actual,previous,current,reference,beforeTyped,afterTyped,pu,cu,membership⟩ := sourceNativeGraphSetRun_membership run
  have same : address = actual := Value.reference.inj reference
  subst actual
  intro node member
  have nextMember : .integer (label node) ∈ values := by rw [encoded]; exact List.mem_map.mpr ⟨node,member,rfl⟩
  have currentEqual : current.map Value.integer = values := Object.set.inj (Option.some.inj (afterTyped.symm.trans afterType))
  have currentMember : label node ∈ current := by simpa only [← currentEqual,List.mem_map,Value.integer.injEq,exists_eq_right] using nextMember
  have previousMember := (membership (label node)).mp currentMember
  rw [if_neg noAdd] at previousMember
  have previousEqual : previous.map Value.integer = encodeNodes label nodes := Object.set.inj (Option.some.inj (beforeTyped.symm.trans typed))
  have old : .integer (label node) ∈ encodeNodes label nodes := by rw [← previousEqual]; exact List.mem_map.mpr ⟨label node,previousMember.2,rfl⟩
  obtain ⟨oldNode,belongs,equal⟩ := List.mem_map.mp old
  exact List.mem_map.mpr ⟨oldNode,belongs,Value.integer.inj equal⟩

end LNF.Reducible.DfsD3
