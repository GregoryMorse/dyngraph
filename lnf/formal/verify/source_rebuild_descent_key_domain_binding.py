"""Versioned binding for actual constructor node edge descent key domains."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_existing_rows_binding
import source_rebuild_descent_consistency_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.snapshotChildData_freshKeyDomain', 'LNF.Reducible.DfsD3.snapshotChildData_addEdge_keyDomain', 'LNF.Reducible.DfsD3.snapshotParentData_addEdge_keyDomain', 'LNF.Reducible.DfsD3.sourceTreeAddNode_childParentKeyDomain', 'LNF.Reducible.DfsD3.sourceTreeAddEdge_childParentKeyDomain', 'LNF.Reducible.DfsD3.sourceTreeConstructor_childParentKeyDomain', 'LNF.Reducible.DfsD3.sourceRebuildDescend_childParentKeyDomain']
def products():
    name = 'REBUILD_DESCENT_CONSISTENCY_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceTreeKeyDomains','SourceRebuildDescentKeyDomain'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual constructor/node/default-edge/descent runs. BEFORE native storage/field reads/types, partial child-list view, actual root/parent rows and equal missing-key domains. Fresh node/descent retain explicit BEFORE child/parent absence and owned private stack. Edge unparented guard is derived from execution. No assumed full vertex universe or visited-to-constructed equivalence.',
        'closed_clause': 'Actual constructor starts with only the virtual-root child/parent key. Actual fresh-node writes extend both key domains by exactly the node; actual edge operations preserve both domains. Actual descent composes node/edge effects and both tuple frames to derive exact final missing-key equivalences and equal child/parent key domains. Seven roots; no desired AFTER domain or SourceOuterMemory premise.',
        'residual': 'Next sourceRebuildPrepare_childParentData: derive unchanged child-list and parent payloads through actual visited insertion, interval/reverse writes and iterator allocation using typed/owned tree frames. Compose sourceRebuildPrepare_visitedMembership with exact key extension and sole fresh None pending-child invariant; derive unvisited scan child absence and whole-loop consistency. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_DESCENT_KEY_DOMAIN_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild descent key domain binding changed')
    print('Rebuild descent key domain source binding passed; whole scopes partial.')
if __name__=='__main__':main()
