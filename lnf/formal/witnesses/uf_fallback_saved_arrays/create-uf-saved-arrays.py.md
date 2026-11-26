import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,256*1024**2))
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
s=(p/'SourceRebuildCursorProtection.lean').read_text()
s=s.replace('import LNF.Reducible.SourceRebuildRowOutcome','import LNF.Reducible.SourceRebuildCursorProtection')
s=s.replace('Suspended native cursors survive actual descent. The BEFORE successor\n    field binds the actual tree receiver to its maintained child registry.', 'Saved private arrays survive actual descent. Stack separation is an explicit\n    BEFORE token constraint; tree targets come from actual maintained reads.')
s=s.replace('cursor : Nat','cursor savedToken : Nat').replace('cursor : Nat}', 'cursor savedToken : Nat}')
s=s.replace('cell cursor : Nat','cell cursor savedToken : Nat')
s=s.replace('stack cursor : Nat','stack cursor savedToken : Nat')
s=s.replace('(.privateStorage 11)','(.privateStorage savedToken)')
s=s.replace('_privateCursor','_savedArray').replace('cursorAppendFrame rootOwned owned (by decide)', 'cursorAppendFrame rootOwned owned (by simp)')
# Only stack-mutating methods need token exclusion.
for name in ['sourceRebuildTuplePush_savedArray','sourceRebuildDescend_savedArray']:
 a=s.index('theorem '+name);b=s.find('\ntheorem ',a+1)
 if b<0:b=s.index('\nend ',a)
 t=s[a:b].replace('    (typed :','    (notStack : savedToken ≠ 2)\n    (typed :',1)
 t=t.replace('owned stackOwned (by decide)','owned stackOwned (by simpa [privateStackRole] using notStack)')
 t=t.replace('nodeStack nodeOwner edgeTyped parentPush','nodeStack nodeOwner notStack edgeTyped parentPush')
 t=t.replace('parentStack parentOwner parentTyped childPush','parentStack parentOwner notStack parentTyped childPush')
 s=s[:a]+t+s[b:]
(p/'SourceRebuildSavedArrayDescent.lean').write_text(s)
s=(p/'SourceRebuildPrepareStack.lean').read_text()
s=s[:s.index('\ntheorem sourceRebuildNativeNext_emptyStack')]+ '\nend LNF.Reducible.DfsD3\n'
s=s.replace('import LNF.Reducible.SourceRebuildPrivateStack','import LNF.Reducible.SourceRebuildSavedArrayDescent\nimport LNF.Reducible.SourceRebuildPrepareStack')
s=s.replace('stack : Nat','stack token : Nat').replace('(.privateStorage 2)','(.privateStorage token)').replace('_privateStack','_savedArray')
s=s.replace('Stack payload/ownership through actual clock and iterator preparation,\n    and empty-stack separation from actual native cursor advancement.', 'Arbitrary saved array contents/ownership through actual clock and iterator\n    preparation, using native object types and fresh allocations.')
(p/'SourceRebuildSavedArrayPreparation.lean').write_text(s)
base=(p/'SourceRebuildPendingLoop.lean').read_text()
exitproof=base[base.index('private theorem exitPrivateArrayFrame'):base.index('\ntheorem sourceRebuildPendingStack_nativeNext')]
s='''import LNF.Reducible.SourceRebuildSavedArrayPreparation
import LNF.Reducible.SourceWholeRebuildPendingStack

/-! Saved arrays through the actual native finite DFS loop. Pending stack and
cursor provenance are derived along execution, never assumed at AFTER. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+exitproof+'''
private theorem nativeNextFrame {before : OwnedHeap} {after : Heap}
    {cursor localIndex address token : Nat} {receiver : Value} {index : Int}
    {result : Option Int} {values : List Value}
    (owned : before.owners address = some (.privateStorage token))
    (typed : before.heap address = some (.array values))
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer index]))
    (notCursor : token ≠ 11)
    (run : SourceRebuildNextRun none (.reference cursor) localIndex before.heap result after) :
    after address = some (.array values) := by
  have separate := storage_roles_separate before.owners address cursor
    (.privateStorage token) (.privateStorage 11) owned cursorOwned (by simpa using notCursor)
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    rw [arraySet_result cursorTyped advance]
    exact (replaceObject_other _ _ _ _ separate).trans typed
  | nativeDone => exact typed
  | sortedYield mode => cases mode
  | sortedDone mode => cases mode

private theorem scanFrame {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited cursor localIndex address token : Nat}
    {node time finalTime cursorIndex : Int} {receiver : Value} {rows : List RebuildPendingRow}
    {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (typed : before.heap address = some (.array values))
    (owned : before.owners address = some (.privateStorage token))
    (notStack : token ≠ 2) (notCursor : token ≠ 11)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    after.heap address = some (.array values) := by
  induction run generalizing cursorIndex rows with
  | skip next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    have saved := nativeNextFrame owned typed cursorOwned cursorTyped notCursor next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    exact ih current currentPending cursorOwned currentCursor
      (by simpa only [readAttribute,frame] using childField) saved owned
  | child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have saved := nativeNextFrame owned typed cursorOwned cursorTyped notCursor next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    exact (sourceRebuildDescend_savedArray current currentPending.owned owned notStack saved
      (by simpa only [readAttribute,frame] using childField) descend).2
  | exhausted next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have saved := nativeNextFrame owned typed cursorOwned cursorTyped notCursor next
    exact (exitPrivateArrayFrame current owned saved clock).2

private theorem popFrame {before : OwnedHeap} {after : Heap}
    {stack address token : Nat} {rows values : List Value} {value : Value}
    (stackTyped : before.heap stack = some (.array rows))
    (stackOwned : before.owners stack = some (.privateStorage 2))
    (typed : before.heap address = some (.array values))
    (owned : before.owners address = some (.privateStorage token))
    (notStack : token ≠ 2)
    (pop : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    after address = some (.array values) := by
  have separate := storage_roles_separate before.owners address stack
    (.privateStorage token) (.privateStorage 2) owned stackOwned (by simpa using notStack)
  simp only [arrayPopLast,stackTyped] at pop
  cases reversed : rows.reverse <;> simp only [reversed] at pop
  · cases pop
  · obtain ⟨rfl,rfl⟩ := Option.some.inj pop
    exact (replaceObject_other _ _ _ _ separate).trans typed

theorem sourceRebuildWhile_savedArrayFrame {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited address token : Nat}
    {time finalTime : Int} {rows : List RebuildPendingRow} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (typed : before.heap address = some (.array values))
    (owned : before.owners address = some (.privateStorage token))
    (notStack : token ≠ 2) (notCursor : token ≠ 11)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
      time before finalTime after) :
    after.heap address = before.heap address ∧ after.owners address = some (.privateStorage token) := by
  constructor
  · have result : after.heap address = some (.array values) := by
      induction run generalizing rows with
      | done => exact typed
      | step length notEmpty pop nodeRead preRead prepare scan tail ih =>
        obtain ⟨priorRows,tuple,decomposition,valueEqual,poppedPending,poppedCursor⟩ :=
          sourceRebuildPendingStack_pop pending pop nodeRead preRead
        have poppedTyped := popFrame pending.contents pending.owned typed owned notStack pop
        have poppedHistory : MaintainedBackendHistory tree children intervals reverse graph _ _ :=
          .array (rebuildArrayPop_mutation pop) (.done _)
        have poppedStorage := maintainedHistory_projection storage poppedHistory
        have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
        have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
        have preparedPending := sourceRebuildPendingStack_prepare poppedPending prepare
        obtain ⟨address',receiver,index,equal,cursorOwned,cursorTyped⟩ :=
          sourceRebuildPendingCursor_prepare poppedCursor prepare
        subst_vars
        obtain ⟨preparedOwner,preparedTyped⟩ := sourceRebuildPrepare_savedArray (owned := by exact owned) (typed := by exact poppedTyped) prepare
        obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
        have first := maintainedHistory_attributeFrame attributeTyped poppedHistory
        dsimp only at first
        have second := maintainedHistory_attributeFrame (first.trans attributeTyped) prepareHistory
        dsimp only at second
        have iteratedTyped := scanFrame preparedStorage preparedPending cursorOwned cursorTyped
          (by simpa only [readAttribute,second,first] using childField) preparedTyped preparedOwner notStack notCursor scan
        obtain ⟨iteratedRows,iteratedPending⟩ := sourceRebuildPendingStack_scan preparedStorage preparedPending
          cursorOwned cursorTyped (by simpa only [readAttribute,second,first] using childField) scan
        have scanHistory := sourceRebuildScan_history preparedStorage scan
        have iteratedStorage := maintainedHistory_projection preparedStorage scanHistory
        have third := maintainedHistory_attributeFrame (second.trans (first.trans attributeTyped)) scanHistory
        have iteratedOwner := maintainedHistory_oldOwners preparedStorage scanHistory _ _ preparedOwner
        exact ih iteratedStorage iteratedPending
          (by simpa only [readAttribute,third,second,first] using childField) iteratedTyped iteratedOwner
    exact result.trans typed.symm
  · exact maintainedHistory_oldOwners storage (sourceRebuildWhile_history storage run) _ _ owned

end LNF.Reducible.DfsD3
'''
(p/'SourceRebuildSavedArrayLoop.lean').write_text(s)
s=(p/'SourceUfFallbackSavedDictionaries.lean').read_text()
s=s.replace('import LNF.Reducible.SourceUfRebuildSavedDictionaries','import LNF.Reducible.SourceUfFallbackSavedDictionaries\nimport LNF.Reducible.SourceRebuildSavedArrayLoop')
s=s.replace('Original saved native dictionaries are protected through the actual first\n_rebuild statement and interrupted sweep. Only BEFORE dictionary reads and\nowners are premises; saved arrays/rows and the fallback catch remain open.', 'Saved private arrays survive actual native DFS and the interrupted sweep.\nStack/cursor token exclusions are explicit; rows are covered when their actual\nBEFORE array type and owner are supplied. Catch/rejection remains open.')
s=s.replace('_dfsSavedDictionaryFrame','_dfsSavedArrayFrame').replace('_savedDictionaryFrame','_savedArrayFrame')
s=s.replace('{mode : Option Nat} {entries : Int → Option Value} {order : List Int}', '{values : List Value}')
s=s.replace('(.dictionary entries order)','(.array values)').replace('intervals reverse mode before after','intervals reverse none before after').replace('lp forest mode before after','lp forest none before after')
s=s.replace('    (run : SourceUf', '    (notStack : token ≠ 2) (notCursor : token ≠ 11)\n    (run : SourceUf')
s=s.replace('    have fourth := sourceRebuildWhile_savedArrayFrame constructedStorage', '''    obtain ⟨tuple,pending⟩ := sourceRebuildSetupSeed_pendingStack argumentsLive setup seed
    obtain ⟨attributeOrder,attributes⟩ := sourceBackendSeed_attributes seed
    have fourth := sourceRebuildWhile_savedArrayFrame constructedStorage pending
      (by simp [readAttribute,attributes,constructorAttributes,attributePut])''')
s=s.replace('(third.2.trans (second.2.trans (first.2.trans owned))) loop','(third.2.trans (second.2.trans (first.2.trans owned))) notStack notCursor loop')
s=s.replace('ufAttributeAssign_dictionaryFrame','ufAttributeAssign_arrayFrame')
s=s.replace('live registry typed owned dfs','live registry typed owned notStack notCursor dfs')
(p/'SourceUfFallbackSavedArrays.lean').write_text(s)
