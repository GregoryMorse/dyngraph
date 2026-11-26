import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfDryRunExtend.lean');s=p.read_text().replace('entries rv |>.getD (.integer 0) = .integer 1','(entries rv).getD (.integer 0) = .integer 1').replace('prefix','initialData')
a=s.index('theorem sourceUfCaller_registrationDfsDryRun_savedInputs')
insert='''private theorem registry_dryRun {before after : OwnedHeap} {layout : UfDryRunLayout} {head : Int}
    {seeds body dictionary : Nat} {result : UfDryRunOutcome} {family : Int → StorageRole}
    (registry : ArrayCellRegistry before dictionary family)
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) : ArrayCellRegistry after dictionary family := by
  obtain ⟨entries,order,typed⟩ := registry.typed
  have dictionaryFrame := sourceUfDryRunExtend_dictionaryFrame typed run
  refine ⟨⟨entries,order,dictionaryFrame.1.trans typed⟩,?_⟩
  intro key value read
  have old : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa [readSubscript,dictionaryFrame.1] using read
  obtain ⟨cell,values,reference,owned,array⟩ := registry.cells key value old
  have frame := sourceUfDryRunExtend_arrayFrame array run
  exact ⟨cell,values,reference,frame.2.trans owned,frame.1.trans array⟩

theorem sourceUfDryRunExtend_savedInputs {before after : OwnedHeap} {layout : UfDryRunLayout} {head : Int}
    {seeds body : Nat} {result : UfDryRunOutcome} {saved : UfInsertionSaved} {data : UfInsertionPayload} {links : List UfSavedLink}
    (memory : UfInsertionSavedMemory before saved) (outer : UfInsertionOuterSavedMemory before saved links)
    (contents : UfInsertionPayloadContents before.heap saved data)
    (tupleOwner : before.owners saved.dfsTuple = some (.privateStorage 32))
    (tuple : before.heap saved.tuple = some (.array (ufInsertionTupleValuesForDry saved)))
    (list : before.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))))
    (rows : UfSavedLinksContents before.heap links)
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = before.heap saved.tuple ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have level : SnapshotLevelOwned after.owners saved.dfs.level := by
    cases typed : data.dfs.level with
    | none =>
      have same : saved.dfs.level = .none := by simpa only [SnapshotLevelContents,typed] using contents.dfs.level
      simp [SnapshotLevelOwned,same]
    | some value =>
      obtain ⟨address,reference,heap⟩ := (show ∃ address, saved.dfs.level = .reference address ∧
        before.heap address = some (.dictionary value.1 value.2) from by
          simpa only [SnapshotLevelContents,typed] using contents.dfs.level)
      have owned : before.owners address = some (.privateStorage 30) := by
        simpa only [SnapshotLevelOwned,reference] using memory.dfs.levelOwned
      simpa only [SnapshotLevelOwned,reference] using (sourceUfDryRunExtend_dictionaryFrame heap run).2.trans owned
  have native : UfInsertionSavedMemory after saved :=
    ⟨⟨(sourceUfDryRunExtend_dictionaryFrame contents.dfs.children.typed run).2.trans memory.dfs.childrenOwned,
      registry_dryRun memory.dfs.childCells run,
      (sourceUfDryRunExtend_dictionaryFrame contents.dfs.parents run).2.trans memory.dfs.parentsOwned,
      (sourceUfDryRunExtend_arrayFrame contents.dfs.roots run).2.trans memory.dfs.rootsOwned,level,
      (sourceUfDryRunExtend_dictionaryFrame contents.dfs.intervals.typed run).2.trans memory.dfs.intervalsOwned,
      registry_dryRun memory.dfs.intervalCells run,
      (sourceUfDryRunExtend_dictionaryFrame contents.dfs.reverse run).2.trans memory.dfs.reverseOwned⟩,
      (sourceUfDryRunExtend_dictionaryFrame contents.children run).2.trans memory.childRowsOwned,
      (sourceUfDryRunExtend_dictionaryFrame contents.intervals run).2.trans memory.intervalRowsOwned⟩
  have finalOuter : UfInsertionOuterSavedMemory after saved links :=
    ⟨(sourceUfDryRunExtend_dictionaryFrame contents.forest run).2.trans outer.forest,
      (sourceUfDryRunExtend_arrayFrame list run).2.trans outer.linksOwned,
      (fun link member => (sourceUfDryRunExtend_arrayFrame (rows link member) run).2.trans (outer.rows link member)),
      (sourceUfDryRunExtend_dictionaryFrame contents.parents run).2.trans outer.parents,
      (sourceUfDryRunExtend_dictionaryFrame contents.types run).2.trans outer.types,
      (sourceUfDryRunExtend_arrayFrame contents.counts run).2.trans outer.counts,
      (sourceUfDryRunExtend_arrayFrame tuple run).2.trans outer.tuple⟩
  exact ⟨native,finalOuter,sourceUfDryRunExtend_payloadContents contents run,
    (sourceUfDryRunExtend_arrayFrame contents.dfsTuple run).2.trans tupleOwner,
    (sourceUfDryRunExtend_arrayFrame tuple run).1,
    (sourceUfDryRunExtend_arrayFrame list run).1.trans list,
    fun link member => (sourceUfDryRunExtend_arrayFrame (rows link member) run).1.trans (rows link member)⟩

'''
# Tuple values can be any fixed BEFORE list: this reusable theorem does not need target addresses.
insert=insert.replace('{links : List UfSavedLink}','{links : List UfSavedLink} {tupleValues : List Value}')
insert=insert.replace('ufInsertionTupleValuesForDry saved','tupleValues')
s=s[:a]+insert+s[a:]
# Strengthen caller composition to preserve all saved memory, owners and contents.
a=s.index('    UfInsertionPayloadContents after.heap saved data ∧',s.index('theorem sourceUfCaller_registrationDfsDryRun_savedInputs'))
s=s[:a]+'''    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have initialData := sourceUfCaller_registrationDfsProbeSavedMemory storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs
  have result := sourceUfDryRunExtend_savedInputs initialData.1 initialData.2.1 initialData.2.2.1
    initialData.2.2.2.1 initialData.2.2.2.2.1 initialData.2.2.2.2.2.1 initialData.2.2.2.2.2.2.1 dry
  exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,
    result.2.2.2.2.1.trans initialData.2.2.2.2.1,result.2.2.2.2.2⟩

end LNF.Reducible.DfsD3
'''
p.write_text(s)
