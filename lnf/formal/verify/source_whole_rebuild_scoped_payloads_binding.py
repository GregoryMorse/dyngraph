"""Versioned binding for whole actual native rebuild scoped payload initialization."""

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
import source_rebuild_scoped_loop_payloads_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildSetup_scopedChildPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceBackendSeed_scopedChildPayloadLabelDomain', 'LNF.Reducible.DfsD3.sourceWholeRebuild_scopedChildPayloadLabelDomain']
def products():
    name = 'REBUILD_SCOPED_LOOP_PAYLOADS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceWholeRebuildScopedPayloads'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Fixed-vertex native traversal; BEFORE liveness, graph cell registry and semantic graph reads, virtual label0, actual source array/dictionary types with real source-plus-filtered-key enumeration. Actual setup, constructor, while and return are required. No global BEFORE child-payload invariant, semantic frontier, desired AFTER reads or SourceOuterMemory.',
        'closed_clause': 'Whole actual native rebuild establishes scoped real-child payloads relative to its original input heap from arbitrary BEFORE liveness. Actual setup private allocations conserve the initially vacuous domain, actual full backend seed conserves it, the semantic singleton root pending row is derived, the finite loop composes, and actual return tuple allocation preserves the result.',
        'residual': 'Next sourceWholeRebuild_reachableChildCellsFresh: derive freshness relative to original input of every child-list cell reached from the newly constructed tree successor dictionary through actual constructor and node insertion history; combine scoped payload decoding with existing caller ChildMemory/native rows. Bind actual fixed-vertex caller source graph/root enumeration. Semantic Jungle/parent/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'WHOLE_REBUILD_SCOPED_PAYLOADS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild scoped child payloads binding changed')
    print('Whole rebuild scoped payloads source binding passed; whole scopes partial.')
if __name__=='__main__':main()
