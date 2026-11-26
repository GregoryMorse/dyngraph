module

public import LNF.Reducible.SourceRebuildWhileConstructedConsistency
import LNF.Reducible.SourceRebuildSetupSeedRootCoverage

public section

/-! Actual native enumeration coverage and constructed rows compose to native
    child/parent reads for each semantic graph vertex. Key-order completeness is
    a BEFORE input here and is discharged by actual registration in the caller. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

private theorem seedNativeConsistency {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SnapshotChildParentConsistency (fun key => if key = root then some [] else none)
      (fun key => if key = root then some .none else none) ∧
    SnapshotUniqueChildLists (fun key => if key = root then some [] else none) := by
  cases run with
  | seed tree clock => exact (sourceTreeConstructor_childParentConsistency tree).2.2

private theorem wholeNativeConstruction {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none
      before after) :
    ∃ childAfter parentAfter childOrderAfter parentOrderAfter current,
      SnapshotDictionaryLists after.heap layout.successors childAfter childOrderAfter ∧
      after.heap layout.parents = some (.dictionary parentAfter parentOrderAfter) ∧
      after.heap visited = some (.set current) ∧
      SnapshotSameChildParentKeys childAfter parentAfter ∧
      SourceRebuildConstructedKeys childAfter 0 current none ∧
      SnapshotChildParentConsistency childAfter parentAfter ∧
      SnapshotUniqueChildLists childAfter := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    obtain ⟨tuple,header,view,parentTyped,sameKeys,pending,keyRows,visitedOwned,visitedTyped,keys⟩ :=
      sourceRebuildSeed_constructedKeys live setup seed
    obtain ⟨consistent,unique⟩ := seedNativeConsistency seed
    obtain ⟨childAfter,parentAfter,childOrderAfter,parentOrderAfter,current,
        finalView,finalParents,finalVisited,finalSame,finalKeys,finalConsistent,finalUnique⟩ :=
      sourceRebuildWhile_constructedConsistency storage header view parentTyped sameKeys consistent unique
        pending keyRows visitedOwned visitedTyped keys (Or.inr rfl) loop
    exact ⟨childAfter,parentAfter,childOrderAfter,parentOrderAfter,current,
      snapshotDictionaryLists_existingFrame finalView (allocateOwned_existingObjects returnTuple),
      (allocateOwned_existingObjects returnTuple _ _ finalParents).trans finalParents,
      (allocateOwned_existingObjects returnTuple _ _ finalVisited).trans finalVisited,
      finalSame,finalKeys,finalConsistent,finalUnique⟩

private theorem enumeratedKey {sourceValues : List Value} {keys : List Int} {key : Int}
    (member : key ∈ keys) : .integer key ∈ sourceValues ++
      (keys.filter (fun candidate => !decide (Value.integer candidate ∈ sourceValues))).map Value.integer := by
  by_cases present : Value.integer key ∈ sourceValues
  · exact List.mem_append.mpr (Or.inl present)
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨key,List.mem_filter.mpr ⟨member,by simp [present]⟩,rfl⟩))

theorem sourceWholeRebuild_constructedRowDomain {V : Type u}
    {before after : OwnedHeap} {treeLayout : TreeConstructorLayout}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {sources allsources stack visited intervals reverse : Nat}
    {sourceValues : List Value} {entries : Int → Option Value} {keys : List Int}
    (live : StorageLive before) (registry : GraphCellRegistry before layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors) (virtualLabel : layout.label none = 0)
    (sourceTyped : before.heap sources = some (.array sourceValues))
    (dictionaryTyped : before.heap layout.dictionary = some (.dictionary entries keys))
    (keyOrder : ∀ key, entries key ≠ none → key ∈ keys)
    (real : ∀ value ∈ sourceValues ++ (keys.filter (fun key => !decide (.integer key ∈ sourceValues))).map Value.integer,
      ∃ node : V, value = .integer (layout.label (some node)))
    (run : SourceWholeRebuildRun treeLayout sources layout.dictionary allsources stack visited intervals reverse none before after) :
    ∃ childData parentData childOrder parentOrder current,
      SnapshotDictionaryLists after.heap treeLayout.successors childData childOrder ∧
      after.heap treeLayout.parents = some (.dictionary parentData parentOrder) ∧
      after.heap visited = some (.set current) ∧
      SnapshotSameChildParentKeys childData parentData ∧
      SourceRebuildConstructedKeys childData 0 current none ∧
      SnapshotChildParentConsistency childData parentData ∧
      SnapshotUniqueChildLists childData ∧
      ∀ node : V, ∃ cell values parent,
        readSubscript after.heap (.reference treeLayout.successors) (.integer (layout.label (some node))) = some (.reference cell) ∧
        after.heap cell = some (.array values) ∧
        readSubscript after.heap (.reference treeLayout.parents) (.integer (layout.label (some node))) = some parent := by
  obtain ⟨childData,parentData,childOrder,parentOrder,current,view,parents,visitedTyped,sameKeys,frontier,consistent,unique⟩ :=
    wholeNativeConstruction live registry run
  have coverage := sourceWholeRebuild_rootCoverage live registry reads virtualLabel sourceTyped dictionaryTyped real run
  refine ⟨childData,parentData,childOrder,parentOrder,current,view,parents,visitedTyped,sameKeys,frontier,consistent,unique,?_⟩
  intro node
  have read := reads.cellRead (some node) (by simp)
  have entry : entries (layout.label (some node)) = some (.reference (layout.cell (some node))) := by
    simpa only [readSubscript,dictionaryTyped] using read
  have enumerated := enumeratedKey (sourceValues := sourceValues)
    (keyOrder _ (by rw [entry]; simp))
  have member : Value.integer (layout.label (some node)) ∈ current := by
    simpa [nativeIntSetContains,visitedTyped] using coverage _ enumerated
  have childPresent : childData (layout.label (some node)) ≠ none := by
    intro absent
    exact ((frontier _).mp absent).2.1 member
  have parentPresent : parentData (layout.label (some node)) ≠ none := by
    intro absent
    exact childPresent ((sameKeys _).mpr absent)
  obtain ⟨values,childRow⟩ := Option.ne_none_iff_exists'.mp childPresent
  obtain ⟨parent,parentRow⟩ := Option.ne_none_iff_exists'.mp parentPresent
  obtain ⟨cell,childRead,cellTyped⟩ := snapshotDictionaryLists_dataRead view childRow
  exact ⟨cell,values,parent,childRead,cellTyped,by simpa only [readSubscript,parents] using parentRow⟩

end LNF.Reducible.DfsD3
