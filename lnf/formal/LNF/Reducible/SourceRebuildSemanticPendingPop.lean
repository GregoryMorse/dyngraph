module

public import LNF.Reducible.SourceRebuildSemanticPreparation
import LNF.Reducible.SourceDfsCallerMovedCapture

public section

/-! Semantic pending obligations read actual owned cursors; virtual-root row
    uses source-list contents. Actual pop partitions obligations without loss. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

@[expose] def sourceRebuildSemanticReceiver {V : Type u} (layout : GraphSourceLayout (Option V))
    (allsources : Nat) : Option V → Value
  | none => .reference allsources
  | some node => .reference (layout.cell (some node))

@[expose] def sourceRebuildSemanticValues {V : Type u} (layout : GraphSourceLayout (Option V))
    (successors : Option V → List (Option V)) (rootValues : List Value) : Option V → List Value
  | none => rootValues
  | some node => encodeNodes layout.label (successors (some node))

@[expose] def SourceRebuildSemanticPendingDebt {V : Type u} (state : OwnedHeap)
    (layout : GraphSourceLayout (Option V)) (successors : Option V → List (Option V))
    (rootValues : List Value) (allsources visited : Nat) (row : RebuildPendingRow) (candidate : Int) : Prop :=
  ∃ node : Option V, row.2.1 = layout.label node ∧
    ((row.2.2 = .none ∧ candidate = row.2.1 ∧
      nativeIntSetContains state.heap (.reference visited) candidate = some false) ∨
    ∃ address index, row.2.2 = .reference address ∧
      state.owners address = some (.privateStorage 11) ∧
      state.heap address = some (.array [sourceRebuildSemanticReceiver layout allsources node,.integer index]) ∧
      SourceRebuildSuffixDebt state.heap visited
        (sourceRebuildSemanticValues layout successors rootValues node) index candidate)

@[expose] def SourceRebuildSemanticFrontier {V : Type u} (state : OwnedHeap)
    (layout : GraphSourceLayout (Option V)) (successors : Option V → List (Option V))
    (rootValues : List Value) (allsources visited : Nat) (rows : List RebuildPendingRow) : Prop :=
  ∀ node : V, nativeIntSetContains state.heap (.reference visited) (layout.label (some node)) = some true →
    ∀ child ∈ successors (some node),
      nativeIntSetContains state.heap (.reference visited) (layout.label child) = some false →
      ∃ row ∈ rows, SourceRebuildSemanticPendingDebt state layout successors rootValues allsources visited row (layout.label child)

theorem sourceRebuildSemanticPendingDebt_popFrame {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues previous : List Value} {before : OwnedHeap} {after : Heap}
    {stack allsources visited : Nat} {value : Value}
    (owned : before.owners stack = some privateStackRole)
    (visitedTyped : before.heap visited = some (.set previous))
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    ∀ row candidate, SourceRebuildSemanticPendingDebt ⟨after,before.owners⟩ layout successors rootValues allsources visited row candidate ↔
      SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate := by
  have visitedFrame := arrayMutation_setObjectFrame (rebuildArrayPop_mutation run) visited previous visitedTyped
  have cursorFrame : ∀ address, before.owners address = some (.privateStorage 11) → after address = before.heap address := by
    intro address cursorOwned
    exact callerArrayPop_addressFrame
      (storage_roles_separate before.owners address stack (.privateStorage 11) privateStackRole cursorOwned owned (by decide)) run
  intro row candidate
  constructor
  · rintro ⟨node,label,none | ⟨address,index,equal,cursorOwned,cursorTyped,debt⟩⟩
    · exact ⟨node,label,Or.inl (by simpa only [nativeIntSetContains,visitedFrame] using none)⟩
    · refine ⟨node,label,Or.inr ⟨address,index,equal,cursorOwned,?_,?_⟩⟩
      · simpa only [cursorFrame address cursorOwned] using cursorTyped
      · simpa only [SourceRebuildSuffixDebt,nativeIntSetContains,visitedFrame] using debt
  · rintro ⟨node,label,none | ⟨address,index,equal,cursorOwned,cursorTyped,debt⟩⟩
    · exact ⟨node,label,Or.inl (by simpa only [nativeIntSetContains,visitedFrame] using none)⟩
    · refine ⟨node,label,Or.inr ⟨address,index,equal,cursorOwned,?_,?_⟩⟩
      · simpa only [cursorFrame address cursorOwned] using cursorTyped
      · simpa only [SourceRebuildSuffixDebt,nativeIntSetContains,visitedFrame] using debt

theorem sourceRebuildPendingSemanticFrontier_pop {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues previous : List Value} {before : OwnedHeap} {after : Heap}
    {stack allsources visited : Nat} {rows : List RebuildPendingRow} {value pre : Value} {node : Int}
    (pending : SourceRebuildPendingStack before stack rows)
    (visitedTyped : before.heap visited = some (.set previous))
    (run : arrayPopLast before.heap (.reference stack) = some (value,after))
    (nodeRead : readSubscript after value (.integer 0) = some (.integer node))
    (preRead : readSubscript after value (.integer 1) = some pre) :
    ∃ priorRows tuple, rows = priorRows ++ [(tuple,node,pre)] ∧ value = .reference tuple ∧
      SourceRebuildPendingStack ⟨after,before.owners⟩ stack priorRows ∧
      SourceRebuildPendingCursor ⟨after,before.owners⟩ pre ∧
      ∀ candidate, (∃ row ∈ rows, SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate) ↔
        SourceRebuildSemanticPendingDebt ⟨after,before.owners⟩ layout successors rootValues allsources visited (tuple,node,pre) candidate ∨
        ∃ row ∈ priorRows, SourceRebuildSemanticPendingDebt ⟨after,before.owners⟩ layout successors rootValues allsources visited row candidate := by
  obtain ⟨priorRows,tuple,decomposition,valueEqual,afterPending,poppedCursor⟩ :=
    sourceRebuildPendingStack_pop pending run nodeRead preRead
  have frame := sourceRebuildSemanticPendingDebt_popFrame (layout := layout) (successors := successors)
    (rootValues := rootValues) (allsources := allsources) pending.owned visitedTyped run
  refine ⟨priorRows,tuple,decomposition,valueEqual,afterPending,poppedCursor,?_⟩
  intro candidate
  constructor
  · rintro ⟨row,member,debt⟩
    have afterDebt := (frame row candidate).mpr debt
    rw [decomposition,List.mem_append,List.mem_singleton] at member
    rcases member with prior | equal
    · exact Or.inr ⟨row,prior,afterDebt⟩
    · subst row
      exact Or.inl afterDebt
  · rintro (debt | ⟨row,member,debt⟩)
    · exact ⟨(tuple,node,pre),by simp [decomposition],(frame _ candidate).mp debt⟩
    · exact ⟨row,by simp [decomposition,member],(frame row candidate).mp debt⟩

end LNF.Reducible.DfsD3
