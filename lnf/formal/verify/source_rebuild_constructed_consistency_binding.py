"""Versioned binding for actual whole native rebuild constructed consistency."""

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
import source_rebuild_while_constructed_keys_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceBackendSeed_nativeKeyRows', 'LNF.Reducible.DfsD3.sourceRebuildSeed_constructedKeys', 'LNF.Reducible.DfsD3.sourceWholeRebuild_constructedKeys', 'LNF.Reducible.DfsD3.sourceRebuildScan_pendingConstructedConsistency', 'LNF.Reducible.DfsD3.sourceRebuildWhile_constructedConsistency', 'LNF.Reducible.DfsD3.sourceWholeRebuild_constructedConsistency']
def products():
    name = 'REBUILD_WHILE_CONSTRUCTED_KEYS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildSeedConstructedKeys', 'SourceRebuildScanConstructedConsistency', 'SourceRebuildWhileConstructedConsistency'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual finite native SourceWholeRebuildRun on tagged native graph input, with NativeGraphInputReads. General while/scan support uses BEFORE maintained storage, typed partial row views, pending/visited frontier and consistency. Constructor outputs and allocation frames discharge those premises for whole rebuild. Fixed-vertex edge-update scope; no SourceOuterMemory, assumed coverage, termination, unchanged AFTER state or semantic Jungle certificate.',
        'closed_clause': 'Actual setup/constructor seed discharges the native while header, initial root/None tuple, empty visited set and constructed-key frontier. Whole finite native rebuild, including fresh returned tuple, derives equal child/parent key domains and closed row frontier. Joint actual scan/while additionally derives child-to-parent consistency and unique child lists using false visited guards for fresh descent. Six roots; no desired AFTER premises.',
        'residual': 'Next sourceWholeRebuild_constructedRowDomain: compose actual whole constructed frontier with audited sourceWholeRebuild_rootCoverage and actual source/key enumeration; derive child/parent row presence for each in-scope graph label. Reuse native visited-set equality rather than assume coverage or AFTER reads. Reverse parent/child incidence, acyclicity, semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_CONSTRUCTED_CONSISTENCY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild constructed consistency binding changed')
    print('Rebuild constructed consistency source binding passed; whole scopes partial.')
if __name__=='__main__':main()
