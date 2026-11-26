"""Versioned binding for actual rebuild time bounds."""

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
import source_caller_constructed_clock_rows_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildPrepare_timeCases', 'LNF.Reducible.DfsD3.sourceRebuildWhile_timeMonotone']
def products():
    name = 'CALLER_CONSTRUCTED_CLOCK_ROWS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildTimeBounds'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Literal SourceRebuildPrepareRun and SourceRebuildWhileRun on actual heaps, arbitrary native/sorted order and Int input time. Monotonicity derives from source branches and finite execution. Combined with initial time one, every executed tail clock is nonnegative; interval payload nonnegativity still needs a preserved payload invariant.',
        'closed_clause': 'Actual prepare advances time by precisely the fresh-entry indicator, without a visited-set typing premise. Induction over actual prepare/scan/tail proves sourceRebuildWhile_timeMonotone for every finite native or sorted run. Two roots; no desired AFTER time, reads or SourceOuterMemory premises.',
        'residual': 'Next sourceRebuildEnterClock_intervalPayloadNonnegative: reuse actual interval store, dictionary/array frames and payload-shape proof, tracking nonnegative start and optional post. Compose scan/prepare/while using sourceRebuildWhile_timeMonotone and initial time one, then project completed Int rows to Nat. Reverse-clock decoding/correspondence, semantic Jungle, reverse incidence, acyclicity, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_TIME_BOUNDS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild time bounds binding changed')
    print('Rebuild time bounds source binding passed; whole scopes partial.')
if __name__=='__main__':main()
