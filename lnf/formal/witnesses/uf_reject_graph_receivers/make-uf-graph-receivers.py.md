from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
s=(p/'SourceUfRejectOriginalCounter.lean').read_text()
helper=s[s.index('theorem sourceUfInsertionRestore_counterFrame'):s.index('theorem sourceUfReject_dryEscape_originalCounter')]
helper=helper.replace('sourceUfInsertionRestore_counterFrame','sourceUfInsertionRestore_graphPointerFrame').replace('{count : Int}', '{target : Nat} {name : String}\n    (selected : name = "succ" ∨ name = "pred")').replace('"rejected_ops"','name').replace('(.integer count)','(.reference target)')
helper=helper.replace('(by decide)', '(by rcases selected with rfl | rfl <;> decide)')
# General name disequalities, and reuse pointer frames at forest/loop suffix.
a=helper.index('    have forestField :')
helper=helper[:a]+'''    have forestField : readAttribute forestAfter.heap (.reference self) name = some (.reference target) := by
      cases forestRun with
      | @restore lp forest source list bound restored forestAfter lpLocal forestLocal linksLocal lpWrite forestRead forestRestore linksRestore =>
        exact sourceUfForestSuffix_pointerFrame reverseField
          (by rcases selected with rfl | rfl <;> decide)
          (by rcases selected with rfl | rfl <;> decide)
          (by rcases selected with rfl | rfl <;> decide) lpWrite forestRestore linksRestore
    exact sourceUfLoopRestore_pointerFrame forestField
      (by rcases selected with rfl | rfl <;> decide)
      (by rcases selected with rfl | rfl <;> decide)
      (by rcases selected with rfl | rfl <;> decide)
      (by rcases selected with rfl | rfl <;> decide)
      (by rcases selected with rfl | rfl <;> decide) loopRun

'''
main=s[s.index('theorem sourceUfReject_dryEscape_originalCounter'):s.index('\nend LNF.')]
main=main.replace('sourceUfReject_dryEscape_originalCounter','sourceUfReject_dryEscape_graphReceiverBinding').replace('{x y count : Int}', '{x y : Int} {target : Nat} {name : String}\n    (selected : name = "succ" ∨ name = "pred")').replace('"rejected_ops"','name').replace('(.integer count)','(.reference target)')
main=main.replace('readAttribute final.heap (.reference self) name = some (.integer (count + 1)) := by','''readAttribute registered.heap (.reference self) name = some (.reference target) ∧
    readAttribute inserted.heap (.reference self) name = some (.reference target) ∧
    readAttribute probed.heap (.reference self) name = some (.reference target) ∧
    readAttribute final.heap (.reference self) name = some (.reference target) := by''')
main=main.replace('(by decide : name ≠ "parent")','(by rcases selected with rfl | rfl <;> decide)')
a=main.index('      have restoredField :=')
main=main[:a]+'''      have restoredField := sourceUfInsertionRestore_graphPointerFrame selected cleanedField restore
      have finalField := ((sourceUfRejectReturn_frames finish).2.2.1 self name
        (by rcases selected with rfl | rfl <;> decide)).trans restoredField
      exact ⟨by simpa only [readAttribute,captureFrame] using original,
        by simpa only [readAttribute,edgeFrame,captureFrame] using original,
        probedField,finalField⟩
'''
extra='''
/- The predecessor attribute is evaluated after the successor mutation. -/
theorem sourceCallerEdge_graphReceiverEvaluations
    {before after : OwnedHeap} {self succ pred : Nat} {x y : Int}
    (succField : readAttribute before.heap (.reference self) "succ" = some (.reference succ))
    (predField : readAttribute before.heap (.reference self) "pred" = some (.reference pred))
    (run : SourceCallerEdgeRun .add succ pred x y before after) :
    ∃ middle successor predecessor,
      readAttribute before.heap (.reference self) "succ" = some (.reference succ) ∧
      readSubscript before.heap (.reference succ) (.integer x) = some successor ∧
      SourceNativeGraphSetRun .add before.heap successor y middle ∧
      readAttribute middle (.reference self) "pred" = some (.reference pred) ∧
      readSubscript middle (.reference pred) (.integer y) = some predecessor ∧
      SourceNativeGraphSetRun .add middle predecessor x after.heap := by
  cases run with
  | edit successorRead successorCall predecessorRead predecessorCall =>
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType predField
    have frame := sourceNativeGraphSetRun_nonSetFrame successorCall _ _ typed trivial
    exact ⟨_,_,_,succField,successorRead,successorCall,
      by simpa only [readAttribute,frame] using predField,predecessorRead,predecessorCall⟩

theorem sourceUfRejectCleanup_graphReceiverEvaluations
    {before after : OwnedHeap} {self succ pred : Nat} {x y : Int} {hadSucc hadPred : Bool}
    (succField : readAttribute before.heap (.reference self) "succ" = some (.reference succ))
    (predField : readAttribute before.heap (.reference self) "pred" = some (.reference pred))
    (run : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after) :
    ∃ middle,
      readAttribute before.heap (.reference self) "succ" = some (.reference succ) ∧
      SourceUfRejectDiscardRun succ x y hadSucc before middle ∧
      readAttribute middle.heap (.reference self) "pred" = some (.reference pred) ∧
      SourceUfRejectDiscardRun pred y x hadPred middle after := by
  cases run with
  | cleanup successor predecessor =>
    have field : readAttribute _ (.reference self) "pred" = some (.reference pred) := by
      cases successor with
      | skip => exact predField
      | discard read call =>
        obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType predField
        have frame := sourceNativeGraphSetRun_nonSetFrame call _ _ typed trivial
        simpa only [readAttribute,frame] using predField
    exact ⟨_,succField,successor,field,predecessor⟩
'''
(p/'SourceUfRejectGraphReceivers.lean').write_text('import LNF.Reducible.SourceUfRejectOriginalObservations\n\n/-! Original graph receiver reads through actual fixed-vertex ESCAPE phases. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\n\n'+helper+main+extra+'\nend LNF.Reducible.DfsD3\n')
