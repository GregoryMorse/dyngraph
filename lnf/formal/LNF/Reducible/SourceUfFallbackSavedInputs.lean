module

public import LNF.Reducible.SourceUfFallbackSavedArrays
import LNF.Reducible.SourceUfDryCall

public section

/-! All native saved helper inputs survive the actual failed fallback. The
public theorem takes ordinary BEFORE saved memory/contents, never AFTER frames.
Capture/caller composition follows in SourceUfCallerFallbackInputs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem registryFrame {before after : OwnedHeap} {dictionary dictionaryToken cellToken : Nat}
    (registry : ArrayCellRegistry before dictionary (fun _ => .privateStorage cellToken))
    (owned : before.owners dictionary = some (.privateStorage dictionaryToken))
    (notStack : cellToken ≠ 2) (notCursor : cellToken ≠ 11)
    (dict : ∀ address token entries order, before.heap address = some (.dictionary entries order) →
      before.owners address = some (.privateStorage token) →
      after.heap address = some (.dictionary entries order) ∧ after.owners address = some (.privateStorage token))
    (array : ∀ address token values, before.heap address = some (.array values) →
      before.owners address = some (.privateStorage token) → token ≠ 2 → token ≠ 11 →
      after.heap address = some (.array values) ∧ after.owners address = some (.privateStorage token)) :
    ArrayCellRegistry after dictionary (fun _ => .privateStorage cellToken) ∧
    after.owners dictionary = some (.privateStorage dictionaryToken) := by
  obtain ⟨entries,order,typed⟩ := registry.typed
  have frame := dict _ _ _ _ typed owned
  refine ⟨⟨⟨entries,order,frame.1⟩,?_⟩,frame.2⟩
  intro key value read
  have old : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa only [readSubscript,frame.1,typed] using read
  obtain ⟨cell,values,reference,cellOwner,cellTyped⟩ := registry.cells key value old
  have row := array _ _ _ cellTyped cellOwner notStack notCursor
  exact ⟨cell,values,reference,row.2,row.1⟩

private theorem listsFrame {before after : OwnedHeap} {dictionary dictionaryToken cellToken : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (registry : ArrayCellRegistry before dictionary (fun _ => .privateStorage cellToken))
    (owned : before.owners dictionary = some (.privateStorage dictionaryToken))
    (contents : SnapshotDictionaryLists before.heap dictionary data order)
    (notStack : cellToken ≠ 2) (notCursor : cellToken ≠ 11)
    (dict : ∀ address token entries order, before.heap address = some (.dictionary entries order) →
      before.owners address = some (.privateStorage token) →
      after.heap address = some (.dictionary entries order) ∧ after.owners address = some (.privateStorage token))
    (array : ∀ address token values, before.heap address = some (.array values) →
      before.owners address = some (.privateStorage token) → token ≠ 2 → token ≠ 11 →
      after.heap address = some (.array values) ∧ after.owners address = some (.privateStorage token)) :
    SnapshotDictionaryLists after.heap dictionary data order := by
  have frame := dict _ _ _ _ contents.typed owned
  apply snapshotDictionaryLists_ofRaw frame.1 contents.absent
  intro key value read
  obtain ⟨cell,values,reference,typed,actual⟩ := contents.cells key value read
  have subscript : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa only [readSubscript,contents.typed] using read
  obtain ⟨ownedCell,ownedValues,ownedReference,cellOwner,cellTyped⟩ := registry.cells key value subscript
  have same : ownedCell = cell := Value.reference.inj (ownedReference.symm.trans reference)
  subst ownedCell
  have row := array _ _ _ typed cellOwner notStack notCursor
  exact ⟨cell,values,reference,row.1,actual⟩

private theorem levelFrame {before after : OwnedHeap} {value : Value}
    {level : Option ((Int → Option Value) × List Int)}
    (owned : SnapshotLevelOwned before.owners value)
    (contents : SnapshotLevelContents before.heap value level)
    (dict : ∀ address token entries order, before.heap address = some (.dictionary entries order) →
      before.owners address = some (.privateStorage token) →
      after.heap address = some (.dictionary entries order) ∧ after.owners address = some (.privateStorage token)) :
    SnapshotLevelOwned after.owners value ∧ SnapshotLevelContents after.heap value level := by
  cases level with
  | none =>
    have equal : value = .none := contents
    subst value
    exact ⟨trivial,rfl⟩
  | some payload =>
    obtain ⟨address,equal,typed⟩ := contents
    subst value
    have frame := dict _ _ _ _ typed owned
    exact ⟨frame.2,address,rfl,frame.1⟩

private theorem savedInputs_nativeFrames {before after : OwnedHeap}
    {saved : UfInsertionSaved} {data : UfInsertionPayload} {links : List UfSavedLink} {tupleValues : List Value}
    (memory : UfInsertionSavedMemory before saved)
    (outer : UfInsertionOuterSavedMemory before saved links)
    (contents : UfInsertionPayloadContents before.heap saved data)
    (tupleOwner : before.owners saved.dfsTuple = some (.privateStorage 32))
    (tuple : before.heap saved.tuple = some (.array tupleValues))
    (list : before.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))))
    (rows : UfSavedLinksContents before.heap links)
    (dict : ∀ address token entries order, before.heap address = some (.dictionary entries order) →
      before.owners address = some (.privateStorage token) →
      after.heap address = some (.dictionary entries order) ∧ after.owners address = some (.privateStorage token))
    (array : ∀ address token values, before.heap address = some (.array values) →
      before.owners address = some (.privateStorage token) → token ≠ 2 → token ≠ 11 →
      after.heap address = some (.array values) ∧ after.owners address = some (.privateStorage token)) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array tupleValues) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have childRegistry := registryFrame memory.dfs.childCells memory.dfs.childrenOwned (by decide) (by decide) dict array
  have intervalRegistry := registryFrame memory.dfs.intervalCells memory.dfs.intervalsOwned (by decide) (by decide) dict array
  have childContents := listsFrame memory.dfs.childCells memory.dfs.childrenOwned contents.dfs.children (by decide) (by decide) dict array
  have intervalContents := listsFrame memory.dfs.intervalCells memory.dfs.intervalsOwned contents.dfs.intervals (by decide) (by decide) dict array
  have dfsParents := dict _ _ _ _ contents.dfs.parents memory.dfs.parentsOwned
  have roots := array _ _ _ contents.dfs.roots memory.dfs.rootsOwned (by decide) (by decide)
  have level := levelFrame memory.dfs.levelOwned contents.dfs.level dict
  have dfsReverse := dict _ _ _ _ contents.dfs.reverse memory.dfs.reverseOwned
  have children := dict _ _ _ _ contents.children memory.childRowsOwned
  have intervals := dict _ _ _ _ contents.intervals memory.intervalRowsOwned
  have forestSaved := dict _ _ _ _ contents.forest outer.forest
  have parentSaved := dict _ _ _ _ contents.parents outer.parents
  have typeSaved := dict _ _ _ _ contents.types outer.types
  have counts := array _ _ _ contents.counts outer.counts (by decide) (by decide)
  have dfsTuple := array _ _ _ contents.dfsTuple tupleOwner (by decide) (by decide)
  have outerTuple := array _ _ _ tuple outer.tuple (by decide) (by decide)
  have linksList := array _ _ _ list outer.linksOwned (by decide) (by decide)
  have linkRows : ∀ link, link ∈ links →
      after.heap link.row = some (.array (ufSavedLinkValues link)) ∧
      after.owners link.row = some (.privateStorage 91) := by
    intro link member
    exact array _ _ _ (rows link member) (outer.rows link member) (by decide) (by decide)
  exact ⟨⟨⟨childRegistry.2,childRegistry.1,dfsParents.2,roots.2,level.1,
      intervalRegistry.2,intervalRegistry.1,dfsReverse.2⟩,children.2,intervals.2⟩,
    ⟨forestSaved.2,linksList.2,(fun link member => (linkRows link member).2),parentSaved.2,
      typeSaved.2,counts.2,outerTuple.2⟩,
    ⟨⟨childContents,dfsParents.1,roots.1,level.2,intervalContents,dfsReverse.1⟩,
      dfsTuple.1,children.1,intervals.1,forestSaved.1,parentSaved.1,typeSaved.1,counts.1⟩,
    dfsTuple.2,outerTuple.1,linksList.1,(fun link member => (linkRows link member).1)⟩


theorem sourceUfFallbackFailure_savedInputs {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest callerToken : Nat}
    {saved : UfInsertionSaved} {data : UfInsertionPayload} {links : List UfSavedLink} {tupleValues : List Value}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (callerOwned : before.owners self = some (.privateStorage callerToken))
    (memory : UfInsertionSavedMemory before saved)
    (outer : UfInsertionOuterSavedMemory before saved links)
    (contents : UfInsertionPayloadContents before.heap saved data)
    (tupleOwner : before.owners saved.dfsTuple = some (.privateStorage 32))
    (tuple : before.heap saved.tuple = some (.array tupleValues))
    (list : before.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))))
    (rows : UfSavedLinksContents before.heap links)
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse
      parents types lp forest none before after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array tupleValues) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have dict : ∀ address token entries order, before.heap address = some (.dictionary entries order) →
      before.owners address = some (.privateStorage token) →
      after.heap address = some (.dictionary entries order) ∧ after.owners address = some (.privateStorage token) := by
    intro address token entries order typed owned
    have frame := sourceUfFallbackFailure_savedDictionaryFrame live registry callerOwned typed owned run
    exact ⟨frame.1.trans typed,frame.2⟩
  have array : ∀ address token values, before.heap address = some (.array values) →
      before.owners address = some (.privateStorage token) → token ≠ 2 → token ≠ 11 →
      after.heap address = some (.array values) ∧ after.owners address = some (.privateStorage token) := by
    intro address token values typed owned notStack notCursor
    have frame := sourceUfFallbackFailure_savedArrayFrame live registry callerOwned typed owned notStack notCursor run
    exact ⟨frame.1.trans typed,frame.2⟩
  exact savedInputs_nativeFrames memory outer contents tupleOwner tuple list rows dict array

/-- The actual leading fallback counter write protects all native saved inputs.
    No unchanged caller attributes are asserted. -/
theorem sourceUfFallbackCounter_savedInputs {before after : OwnedHeap} {self : Nat} {count : Int}
    {saved : UfInsertionSaved} {data : UfInsertionPayload} {links : List UfSavedLink} {tupleValues : List Value}
    (memory : UfInsertionSavedMemory before saved)
    (outer : UfInsertionOuterSavedMemory before saved links)
    (contents : UfInsertionPayloadContents before.heap saved data)
    (tupleOwner : before.owners saved.dfsTuple = some (.privateStorage 32))
    (tuple : before.heap saved.tuple = some (.array tupleValues))
    (list : before.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))))
    (rows : UfSavedLinksContents before.heap links)
    (write : ownedTreeAttributeAssign before self "fallback_ops" (.integer (count + 1)) = some after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array tupleValues) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have dict : ∀ address token entries order, before.heap address = some (.dictionary entries order) →
      before.owners address = some (.privateStorage token) →
      after.heap address = some (.dictionary entries order) ∧ after.owners address = some (.privateStorage token) := by
    intro address token entries order typed owned
    exact ⟨(ufAttributeAssign_dictionaryFrame typed write).trans typed,
      by simpa only [ownedTreeAttributeAssign_owners write] using owned⟩
  have array : ∀ address token values, before.heap address = some (.array values) →
      before.owners address = some (.privateStorage token) → token ≠ 2 → token ≠ 11 →
      after.heap address = some (.array values) ∧ after.owners address = some (.privateStorage token) := by
    intro address token values typed owned notStack notCursor
    exact ⟨(ufAttributeAssign_arrayFrame typed write).trans typed,
      by simpa only [ownedTreeAttributeAssign_owners write] using owned⟩
  exact savedInputs_nativeFrames memory outer contents tupleOwner tuple list rows dict array

end LNF.Reducible.DfsD3
