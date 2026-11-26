"""Versioned binding for actual caller virtual-root parent read."""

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
import source_whole_rebuild_virtual_root_nil_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRedSeqRegistration_wholeRebuildVirtualRootNil', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_wholeRebuildVirtualRootParentRead']
def products():
    name = 'WHOLE_REBUILD_VIRTUAL_ROOT_NIL_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceCallerRebuildVirtualRootParent'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Native order=None; BEFORE live origin, root1/virtual0 injective Option V labels, registered real-node coverage, actual caller initialization/registration/seeding/source allocation and whole rebuild. Python None at virtual zero is distinct from integer0 real-node parent payloads.',
        'closed_clause': 'Actual fixed-vertex registration, chronological edge seeding and native whole rebuild derive virtual-root nil and expose the final pred field, parentDictionary owner, dictionary typing and pred[0]=Python None. Two roots reuse executed root enumeration, whole nil and dictionary lookup; no desired AFTER or SourceOuterMemory premise.',
        'residual': 'Next sourceTreeAddNode_childParentConsistency: define partial snapshot child/parent consistency and derive fresh-node append/update preservation from BEFORE absence using sourceTreeAddNode_data. Then compose actual edge/descent consistency and unique children with executed visited/pending freshness. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_REBUILD_VIRTUAL_ROOT_PARENT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller rebuild virtual root parent binding changed')
    print('Caller rebuild virtual root parent source binding passed; whole scopes partial.')
if __name__=='__main__':main()
