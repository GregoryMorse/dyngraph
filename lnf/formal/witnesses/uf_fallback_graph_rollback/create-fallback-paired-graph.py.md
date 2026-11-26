from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');src=(f/'SourceUfRejectPairedRollback.lean').read_text()
s='''import LNF.Reducible.SourceUfFallbackGraphRows

/-! General paired graph rollback through actual failing fallback. Original
membership flags are explicit; aliased endpoint cells and self edges are allowed.
Caller registration/preamble flag derivation and restore suffix remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+src[src.index('private def conditionalDiscard'):src.index('/-- Actual paired add')]
part=src[src.index('theorem sourceUfReject_pairedGraphRollback'):]
part=part.replace('sourceUfReject_pairedGraphRollback','sourceUfFallbackReject_pairedGraphRollback').replace('{before inserted probed dryAfter final : OwnedHeap}','{before inserted probed entered dryAfter final : OwnedHeap}').replace('{layout : UfDryRunLayout} {body : Nat} {result : UfDryRunOutcome}', '''{layout : TreeConstructorLayout}
    {self sources allsources stack visited freshIntervals freshReverse parents types lp forest token : Nat}
    {mode : Option Nat} {count : Int}''').replace('    (dry : SourceUfDryCallRun layout x y probed dryAfter result body)', '''    (callerOwned : before.owners self = some (.privateStorage token))
    (increment : ownedTreeAttributeAssign probed self "fallback_ops" (.integer (count + 1)) = some entered)
    (fallback : SourceUfFallbackFailureRun layout self succ pred sources allsources stack visited freshIntervals freshReverse parents types lp forest mode entered dryAfter)''')
part=part.replace('  have graph := sourceUfReject_graphRows_afterDryCall insertedStorage dfs dry','''  have insertedOwned : inserted.owners self = some (.privateStorage token) := by
    simpa only [sourceCallerEdgeRun_owners insert] using callerOwned
  have graph := sourceUfFallbackReject_graphRows insertedStorage dfs insertedOwned increment fallback''')
s+=part;(f/'SourceUfFallbackPairedGraphRollback.lean').write_text(s)
