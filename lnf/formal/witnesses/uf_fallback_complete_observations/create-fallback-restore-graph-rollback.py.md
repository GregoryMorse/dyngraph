from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');src=(f/'SourceUfRestorePairedRollback.lean').read_text()
s=src.replace('import LNF.Reducible.SourceUfRejectRestoreGraph','import LNF.Reducible.SourceUfFallbackHelperGraph\nimport LNF.Reducible.SourceUfRestorePairedRollback')
s=s.replace('sourceUfReject_restoreHelper_pairedRollback','sourceUfFallbackReject_restoreHelper_graphRollback').replace('{before captured registered inserted probed dryAfter cleaned final : OwnedHeap}','''{before captured registered inserted probed entered dryAfter cleaned final : OwnedHeap}
    {layout : TreeConstructorLayout} {sources allsources stack visited intervals reverse parents types lp forest : Nat}''')
a=s.index('    {body : Nat}');b=s.index('    (cleanup :',a)
s=s[:a]+'''    {count cost : Int}
    (fallbackRead : readAttribute probed.heap (.reference self) "fallback_ops" = some (.integer count))
    (fallbackWrite : ownedTreeAttributeAssign probed self "fallback_ops" (.integer (count + 1)) = some entered)
    (costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered dryAfter)
'''+s[b:]
s=s.replace('    have paired := sourceUfReject_pairedGraphRollback capturedStorage currentX currentPred succFlag predFlag edge dfs dry cleanup', '''    have capturedOwned := maintainedHistory_oldOwners storage history _ _ selfOwned
    have insertedOwned : inserted.owners self = some (.privateStorage token) := by
      simpa only [sourceCallerEdgeRun_owners edge] using capturedOwned
    have paired := sourceUfFallbackReject_pairedGraphRollback capturedStorage currentX currentPred succFlag predFlag edge dfs capturedOwned fallbackWrite fallback cleanup''')
a=s.index('    have helper :=');b=s.index('    have succRegistry :=',a)
s=s[:a]+'''    have helper := sourceUfFallbackReject_restoreHelper_graphFrame storage predRegistry parentOwned typeOwned selfOwned
      parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned
      forestOwned reads items capture registration edge dfs fallbackRead fallbackWrite costRead fallback cleanup run
    have afterDry := sourceUfFallbackReject_graphRows (sourceCallerEdgeRun_storage capturedStorage edge) dfs insertedOwned fallbackWrite fallback
'''+s[b:]
s=s.replace('    have finalSucc := helper.1.trans (paired.1.trans succFrame)\n    have finalPred := helper.2.1.trans (paired.2.1.trans predFrame)', '''    obtain ⟨cleanSuccEntries,cleanSuccOrder,cleanSuccTyped⟩ := succRegistry.typed
    obtain ⟨cleanPredEntries,cleanPredOrder,cleanPredTyped⟩ := predRegistryClean.typed
    have helperSucc := helper.1 _ _ _ cleanSuccTyped (by simpa only [graphDictionaryRole] using succRegistry.owned)
    have helperPred := helper.1 _ _ _ cleanPredTyped (by simpa only [graphDictionaryRole] using predRegistryClean.owned)
    have finalSucc := helperSucc.trans (paired.1.trans succFrame)
    have finalPred := helperPred.trans (paired.2.1.trans predFrame)''')
s=s.replace('helper.2.2.1 cell values typed','helper.2.1 cell values typed')
s=s.replace('/-! Original fixed-vertex preamble to paired graph rollback through the complete\nprepared helper. Native set enumeration is not claimed unchanged. -/','/-! Actual fixed-vertex preamble binds the original membership flags; actual\nfailing fallback, cleanup and full helper recover original graph dictionaries\nand integer memberships. Native set enumeration is not claimed unchanged. -/')
(f/'SourceUfFallbackRestoreGraphRollback.lean').write_text(s)
