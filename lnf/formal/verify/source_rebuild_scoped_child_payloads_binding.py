"""Versioned binding for fresh-cell scoped child payload seed and actual-operation preservation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_prepared_child_payloads_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceRebuildScopedChildPayloadLabelDomain_decoded', 'sourceRebuildScopedChildPayloadLabelDomain_allocate', 'sourceRebuildScopedChildPayloadLabelDomain_dictionaryWrite', 'sourceRebuildScopedChildPayloadLabelDomain_append', 'sourceRebuildScopedChildPayloadLabelDomain_remove', 'sourceTreeAddNode_scopedChildPayloadLabelDomain', 'sourceTreeAddEdge_scopedChildPayloadLabelDomain', 'sourceRebuildTuplePush_scopedChildPayloadLabelDomain', 'sourceRebuildDescend_scopedChildPayloadLabelDomain', 'sourceRebuildVisitedInsert_scopedChildPayloadLabelDomain', 'sourceRebuildIntervalStore_scopedChildPayloadLabelDomain', 'sourceRebuildEnterClock_scopedChildPayloadLabelDomain', 'sourceRebuildPrepare_scopedChildPayloadLabelDomain', 'sourceRebuildForeignArraySet_scopedChildPayloadLabelDomain', 'sourceRebuildNext_scopedChildPayloadLabelDomain', 'sourceRebuildExitClock_scopedChildPayloadLabelDomain', 'sourceRebuildPop_scopedChildPayloadLabelDomain', 'sourceRebuildScopedChildPayloadLabelDomain_initial', 'sourceRebuildAttributeAssign_scopedChildPayloadLabelDomain', 'sourceTreeConstructor_scopedChildPayloadLabelDomain', 'sourceRebuildScopedChildPayloadLabelDomain_seed']]
def products():
    name = 'REBUILD_PREPARED_CHILD_PAYLOADS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildScopedChildPayloads'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Scoped payload domain quantifies only child-list cells whose addresses are empty in an explicit baseline heap. Initial domain follows from StorageLive on that baseline state; actual complete Tree constructor and two clock dictionary allocations establish the seed for arbitrary live input. Scoped conservation follows actual allocations, dictionary/attribute stores, real-label append/remove, default node/edge descent, both private tuple pushes, visited/clock/iterator preparation, foreign arraySet/next/exit and stack2 pop. No assumptions about unrelated old child cells, desired AFTER payload/frame or SourceOuterMemory. Real yielded child and reachable-cell inclusion still need actual scan/whole-run provenance.',
        'closed_clause': 'Scoped initial domain is derived by liveness excluding ownership at empty baseline addresses. Actual Tree constructor (including optional levels/flags/root list) and actual empty clock constructor establish fresh child arrays with empty real-node payloads; no global BEFORE payload assumption is needed for the seed. Every previously proved primitive/descent/preparation payload conservation argument is carried with the baseline-empty address guard. Attribute stores frame arrays by actual types. Scoped decoding yields exact encodeNodes values excluding the semantic virtual root. This removes the unrelated-old-cell obstruction to composing the existing live-origin caller.',
        'residual': 'Next sourceRebuildWhile_scopedChildPayloadLabelDomain: derive each yielded real child from native semantic graph cursor and root-source label provenance, carry scoped invariant through actual prepare/scan/pop/descent/finite while, and derive actual reachable child cells fresh relative to the rebuild origin. Compose seed, traversal and reachable-cell inclusion into whole-caller encoded child rows. Semantic Jungle/parent/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SCOPED_CHILD_PAYLOADS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild scoped child payloads binding changed')
    print('Rebuild scoped child payloads source binding passed; whole scopes partial.')
if __name__=='__main__':main()
