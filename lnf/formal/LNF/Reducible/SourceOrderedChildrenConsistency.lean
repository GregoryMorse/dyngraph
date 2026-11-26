module

public import LNF.Reducible.SourceOrderedInsertionMemory

public section

/-! Source-produced ordered child rows preserve membership/uniqueness while
    retaining actual insertion positions. Permutation is used for consistency,
    never claimed as exact native enumeration or unchanged ordered payload. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def orderedAddCoreChildren [DecidableEq N] (layout : ChildLayout N) (children : N → List Value)
    (root source target : N) (index : Nat) : N → List Value :=
  let detached := changedChildren children root ((children root).erase (.integer (layout.label target)))
  changedChildren detached source (insertedValues (detached source) (.integer (layout.label target)) index)

theorem orderedAddCoreChildren_perm [DecidableEq N] {layout : ChildLayout N} {children : N → List Value}
    (root source target : N) (index : Nat)
    (rootMember : source = root → .integer (layout.label target) ∈ children root) :
    ∀ node, (orderedAddCoreChildren layout children root source target index node).Perm
      (addCoreChildren layout children root source target node) := by
  intro node
  by_cases virtual : source = root
  · subst source
    by_cases selected : node = root
    · subst node
      simpa [orderedAddCoreChildren,addCoreChildren,changedChildren] using insertedValues_erase_perm (children root) (.integer (layout.label target)) index (rootMember rfl)
    · simp [orderedAddCoreChildren,addCoreChildren,changedChildren,selected]
  · by_cases selected : node = source
    · subst node
      simpa [orderedAddCoreChildren,addCoreChildren,changedChildren,virtual] using insertedValues_perm_append (children source) (.integer (layout.label target)) index
    · simp [orderedAddCoreChildren,addCoreChildren,changedChildren,virtual,selected]

theorem orderedAddCoreChildren_consistent_unique [DecidableEq N] {layout : ChildLayout N}
    {parent : N → Option N} {children : N → List Value}
    (consistent : EncodedChildConsistency layout parent children) (unique : UniqueChildLists children)
    (root source target : N) (index : Nat) (unparented : parent target = some root)
    (rootMember : source = root → .integer (layout.label target) ∈ children root) :
    EncodedChildConsistency layout (changedParent parent target source) (orderedAddCoreChildren layout children root source target index) ∧
      UniqueChildLists (orderedAddCoreChildren layout children root source target index) := by
  have baseline := addCoreChildren_consistent consistent unique root source target unparented
  have baselineUnique := addCoreChildren_unique consistent unique root source target unparented
  have order := orderedAddCoreChildren_perm root source target index rootMember
  refine ⟨?_,?_⟩
  · intro node child member
    exact baseline node child ((order node).mem_iff.mp member)
  · intro node
    exact (order node).nodup_iff.mpr (baselineUnique node)

@[expose] def orderedAddNodeChildren [DecidableEq N] (children : N → List N) (root source target : N) (index : Nat) : N → List N :=
  let detached := changedNodeChildren children root ((children root).erase target)
  changedNodeChildren detached source ((detached source).take index ++ [target] ++ (detached source).drop index)

theorem encoded_orderedAddNodeChildren [DecidableEq N] (layout : ChildLayout N) (children : N → List N)
    (root source target : N) (index : Nat) :
    orderedAddCoreChildren layout (encodedChildren layout children) root source target index =
      encodedChildren layout (orderedAddNodeChildren children root source target index) := by
  funext node
  by_cases virtual : source = root
  · subst source
    by_cases atRoot : node = root <;>
      simp only [orderedAddCoreChildren,orderedAddNodeChildren,encodedChildren,changedChildren,changedNodeChildren,
        atRoot,ite_true,ite_false,insertedValues,encodeNodes_erase layout.label layout.label_injective]
    all_goals simp [encodeNodes,List.map_take,List.map_drop]
  · by_cases atSource : node = source <;> by_cases atRoot : node = root <;>
      simp only [orderedAddCoreChildren,orderedAddNodeChildren,encodedChildren,changedChildren,changedNodeChildren,
        virtual,Ne.symm virtual,atSource,atRoot,ite_true,ite_false,insertedValues,encodeNodes_erase layout.label layout.label_injective]
    all_goals simp [encodeNodes,List.map_take,List.map_drop]

end LNF.Reducible.DfsD3
