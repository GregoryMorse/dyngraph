from pathlib import Path
Path('lnf/formal/LNF/Reducible/SourceUfRebuildPayloadShapes.lean').write_text('''import LNF.Reducible.SourceUfSweepReturnDictionaries
import LNF.Reducible.SourceUfRebuildSweepSnapshot
import LNF.Reducible.SourceUfInsertionValues

/-! Native dictionary/list shapes through actual normal rebuild receiver writes
    and Counter suffix. Ordinary BEFORE storage, no endpoint shape premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem assign3_dictionary {before first second after : OwnedHeap}
    {address self : Nat} {n1 n2 n3 : String} {v1 v2 v3 : Value}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (w1 : ownedTreeAttributeAssign before self n1 v1 = some first)
    (w2 : ownedTreeAttributeAssign first self n2 v2 = some second)
    (w3 : ownedTreeAttributeAssign second self n3 v3 = some after) :
    after.heap address = some (.dictionary entries order) := by
  have firstTyped := (ufAttributeAssign_dictionaryFrame typed w1).trans typed
  have secondTyped := (ufAttributeAssign_dictionaryFrame firstTyped w2).trans firstTyped
  exact (ufAttributeAssign_dictionaryFrame secondTyped w3).trans secondTyped

theorem sourceUfRebuild_sweepDictionaries {before after : OwnedHeap}
    {self pred tree children intervals reverse graph parents types lp forest tuple : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (run : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before after) :
    (∃ entries order, after.heap parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap types = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap forest = some (.dictionary entries order)) := by
  cases run with
  | rebuild evaluated sweep unpack lpLocal parentLocal typeLocal lpWrite parentWrite typeWrite =>
    obtain ⟨⟨pe,po,pt⟩,⟨te,to,tt⟩,⟨fe,fo,ft⟩,_⟩ := sourceUfSweep_returnDictionaries storage registry sweep
    exact ⟨⟨pe,po,assign3_dictionary pt lpWrite parentWrite typeWrite⟩,
      ⟨te,to,assign3_dictionary tt lpWrite parentWrite typeWrite⟩,
      ⟨fe,fo,assign3_dictionary ft lpWrite parentWrite typeWrite⟩⟩

theorem sourceUfRebuild_counterSuffixDictionaryFrame {before after : OwnedHeap}
    {address self counter counts : Nat} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfRebuildCounterSuffixRun self counter counts before after) :
    after.heap address = before.heap address := by
  cases run with
  | suffix typeRead valuesRead counterCall selfGet redGet irrGet listCall countsWrite workWrite sizeRead sizeWrite rebuildsRead rebuildsWrite =>
    have countedTyped := (allocateOwned_existingObjects counterCall _ _ typed).trans typed
    have listedTyped := (allocateOwned_existingObjects listCall _ _ countedTyped).trans countedTyped
    have sizeBoundTyped := assign3_dictionary listedTyped countsWrite workWrite sizeWrite
    exact ((ufAttributeAssign_dictionaryFrame sizeBoundTyped rebuildsWrite).trans sizeBoundTyped).trans typed.symm

theorem sourceUfRebuild_counterSuffixCounts {before after : OwnedHeap} {self counter counts : Nat}
    (run : SourceUfRebuildCounterSuffixRun self counter counts before after) :
    ∃ a b c : Int, after.heap counts = some (.array [.integer a,.integer b,.integer c]) := by
  cases run with
  | @suffix types values a b c size rebuilds counted listed countsBound workBound sizeBound after typeRead valuesRead counterCall selfGet redGet irrGet listCall countsWrite workWrite sizeRead sizeWrite rebuildsRead rebuildsWrite =>
    have listedTyped := (allocateOwned_new_role listCall).2
    have first := (ufAttributeAssign_arrayFrame listedTyped countsWrite).trans listedTyped
    have second := (ufAttributeAssign_arrayFrame first workWrite).trans first
    have third := (ufAttributeAssign_arrayFrame second sizeWrite).trans second
    exact ⟨a,b,c,(ufAttributeAssign_arrayFrame third rebuildsWrite).trans third⟩

end LNF.Reducible.DfsD3
''')
