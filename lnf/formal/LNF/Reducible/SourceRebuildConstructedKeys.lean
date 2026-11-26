module

public import LNF.Reducible.SourceRebuildPrepareTreeData
import LNF.Reducible.SourceRebuildVisitedEvolution

public section

/-! Native constructed row keys are tracked by visited contents and at most one
    pending unentered node. Actual preparation consumes that node; actual descent
    derives freshness from its source guard and creates the next pending key.
    The whole pending-stack/while invariant is still a separate obligation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceRebuildConstructedKeys (data : Int → Option (List Value))
    (root : Int) (visited : List Value) (pending : Option Int) : Prop :=
  ∀ key, data key = none ↔ key ≠ root ∧ .integer key ∉ visited ∧ pending ≠ some key

theorem sourceRebuildPrepare_constructedKeys {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited parents : Nat} {order : Option Nat}
    {root node time nextTime : Int} {pre prepared : Value} {previous : List Value}
    {childData : Int → Option (List Value)} {childOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners visited = some privateVisitedRole)
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (view : SnapshotDictionaryLists before.heap children childData childOrder)
    (typed : before.heap visited = some (.set previous))
    (keys : SourceRebuildConstructedKeys childData root previous
      (if pre = .none then some node else none))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre before prepared nextTime after) :
    ∃ current : List Value, after.heap visited = some (.set current) ∧
      SnapshotDictionaryLists after.heap children childData childOrder ∧
      after.heap parents = before.heap parents ∧
      SourceRebuildConstructedKeys childData root current none := by
  obtain ⟨current,currentTyped,membership,nextTimeEq⟩ := sourceRebuildPrepare_visitedMembership typed run
  obtain ⟨currentView,parentFrame⟩ := sourceRebuildPrepare_childParentData storage owned parentRead view run
  refine ⟨current,currentTyped,currentView,parentFrame,?_⟩
  intro key
  constructor
  · intro missing
    obtain ⟨different,absent,fresh⟩ := (keys key).mp missing
    refine ⟨different,?_,by simp⟩
    intro present
    rcases (membership (.integer key)).mp present with old | ⟨pending,equal⟩
    · exact absent old
    · have same : key = node := Value.integer.inj equal
      apply fresh
      simp [pending,same]
  · rintro ⟨different,absent,_⟩
    apply (keys key).mpr
    refine ⟨different,fun old => absent ((membership _).mpr (Or.inl old)),?_⟩
    intro equal
    by_cases pending : pre = .none
    · have same : node = key := by simpa [pending] using equal
      apply absent
      exact (membership _).mpr (Or.inr ⟨pending,by rw [same]⟩)
    · simp [pending] at equal

theorem sourceRebuildConstructedKeys_unvisitedAbsent {heap : Heap} {visited : Nat}
    {root child : Int} {previous : List Value}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    (typed : heap visited = some (.set previous))
    (keys : SourceRebuildConstructedKeys childData root previous none)
    (sameKeys : SnapshotSameChildParentKeys childData parentData)
    (different : child ≠ root)
    (guard : nativeIntSetContains heap (.reference visited) child = some false) :
    childData child = none ∧ parentData child = none := by
  have absent : .integer child ∉ previous := by
    simpa only [nativeIntSetContains,typed,Option.some.injEq,decide_eq_false_iff_not] using guard
  have missing := (keys child).mpr ⟨different,absent,by simp⟩
  exact ⟨missing,(sameKeys child).mp missing⟩

theorem sourceRebuildDescend_constructedKeys {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots stack token visited : Nat}
    {parent child root : Int} {pre : Value} {previous : List Value}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues parentValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (treeTyped : ∃ entries order, before.heap tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (successorField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsField : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (view : SnapshotDictionaryLists before.heap children childData childOrder)
    (rootData : childData root = some rootValues) (sourceData : childData parent = some parentValues)
    (sameKeys : SnapshotSameChildParentKeys childData parentData)
    (stackOwned : before.owners stack = some (.privateStorage token))
    (visitedTyped : before.heap visited = some (.set previous))
    (keys : SourceRebuildConstructedKeys childData root previous none)
    (different : child ≠ root)
    (guard : nativeIntSetContains before.heap (.reference visited) child = some false)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    ∃ childAfter : Int → Option (List Value), ∃ parentAfter : Int → Option Value,
      SnapshotDictionaryLists after.heap children childAfter (childOrder ++ [child]) ∧
      after.heap parents = some (.dictionary parentAfter (parentOrder ++ [child])) ∧
      after.heap visited = some (.set previous) ∧
      SnapshotSameChildParentKeys childAfter parentAfter ∧
      SourceRebuildConstructedKeys childAfter root previous (some child) := by
  obtain ⟨childAbsent,parentAbsent⟩ := sourceRebuildConstructedKeys_unvisitedAbsent visitedTyped keys sameKeys different guard
  obtain ⟨childAfter,parentAfter,afterView,afterParents,childDomain,parentDomain,afterSameKeys⟩ :=
    sourceRebuildDescend_childParentKeyDomain storage treeTyped rootRead successorField parentField rootsField
      parentTyped rootsTyped view rootData sourceData childAbsent parentAbsent sameKeys stackOwned run
  refine ⟨childAfter,parentAfter,afterView,afterParents,
    (sourceRebuildDescend_visitedFrame run visited previous visitedTyped).trans visitedTyped,afterSameKeys,?_⟩
  intro key
  rw [childDomain key,keys key]
  constructor
  · rintro ⟨fresh,different,absent,_⟩
    exact ⟨different,absent,by simpa using Ne.symm fresh⟩
  · rintro ⟨different,absent,fresh⟩
    have unequal : child ≠ key := by simpa using fresh
    exact ⟨Ne.symm unequal,different,absent,by simp⟩

end LNF.Reducible.DfsD3
