"""Versioned binding for actual caller constructed row domain."""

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
import source_rebuild_constructed_consistency_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceWholeRebuild_constructedRowDomain', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedRowDomain']
def products():
    name = 'REBUILD_CONSTRUCTED_CONSISTENCY_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildConstructedRowDomain', 'SourceCallerConstructedRowDomain'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual finite SourceWholeRebuildRun and BEFORE live/registry, typed source and graph inputs, key completeness and real combined labels. Caller specialization derives these from actual initialization, registration, paired seed edges and source argument allocation, using injective labels, root1/virtual0 and fixed-vertex coverage. No SourceOuterMemory or AFTER contents are premises.',
        'closed_clause': 'Whole finite native rebuild derives actual child-list and parent-dictionary reads for every semantic graph vertex, together with equal row keys, closed frontier, child-to-parent consistency and unique child lists. Actual registration and chronological paired seed edges discharge key-order completeness, real enumeration labels and rebuild input reads. Two roots; no desired AFTER premises.',
        'residual': 'Next sourceRedSeqRegistration_constructedParentReads: compose current native parent rows with audited parentPayloadLabelDomain and virtualRootNil; decode a semantic parent map and link actual child memory to native consistency. Reverse parent/child incidence, acyclicity, semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_CONSTRUCTED_ROW_DOMAIN_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller constructed row domain binding changed')
    print('Caller constructed row domain source binding passed; whole scopes partial.')
if __name__=='__main__':main()
