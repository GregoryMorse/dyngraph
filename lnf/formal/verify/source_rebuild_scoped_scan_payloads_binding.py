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
import source_rebuild_existing_rows_binding
import source_rebuild_scoped_child_payloads_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildScan_scopedChildPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceRebuildRootScan_scopedChildPayloadLabelDomain']
def products():
    name = 'REBUILD_SCOPED_CHILD_PAYLOADS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildScopedScanPayloads'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Fixed-vertex native traversal; BEFORE maintained storage, scoped payloads, private stack2/cursor11 owners and actual cursor contents. Real scans use source graph reads; virtual-root scans use private8 root-list contents whose entries are real labels. No desired AFTER premises or SourceOuterMemory.',
        'closed_clause': 'Actual real-node and virtual-root native scans preserve the fresh-cell scoped child payload domain through arbitrary skips, actual decoded child descent, and actual exhaustion clock writes. Real child labels come from GraphInputReads or the owned root list and executed iterator reads, rather than a per-descent child oracle.',
        'residual': 'Next sourceRebuildWhile_scopedChildPayloadLabelDomain: compose these two scan branches with semantic pending pop/prepare provenance and scoped pop/prepare preservation through finite while. Derive reachable child-cell freshness relative to seed origin, then whole-caller encoded rows. Semantic Jungle/parent/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SCOPED_SCAN_PAYLOADS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild scoped child payloads binding changed')
    print('Rebuild scoped child payloads source binding passed; whole scopes partial.')
if __name__=='__main__':main()
