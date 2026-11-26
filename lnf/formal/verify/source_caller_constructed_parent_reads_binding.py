"""Versioned binding for actual caller constructed semantic consistency."""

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
import source_caller_constructed_row_domain_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildConstructedConsistency_decoded', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedParentReads']
def products():
    name = 'CALLER_CONSTRUCTED_ROW_DOMAIN_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceCallerConstructedParentReads'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Generic bridge compares BEFORE-current native dictionary/list views with actual decoded heap reads, injective labels and native consistency/uniqueness. Caller theorem derives all inputs from actual finite fixed-vertex registration/seed/rebuild execution, root1/virtual0 and finite vertex coverage. No SourceOuterMemory or assumed semantic consistency.',
        'closed_clause': 'Actual native row consistency and decoded child/parent reads imply that every real child has its source as semantic parent and every real child list is duplicate-free. Caller specialization derives these fields jointly from initialization, registration, chronological paired edges and whole finite native rebuild. Two roots; no desired AFTER premises.',
        'residual': 'Next sourceRedSeqRegistration_virtualRowMemory: extend actual decoded child layout and parent reads to the virtual None row using constructor-root row, scoped payload labels and virtualRootNil; compose with current real-node consistency. Reverse parent/child incidence, acyclicity, semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_CONSTRUCTED_PARENT_READS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller constructed parent reads binding changed')
    print('Caller constructed parent reads source binding passed; whole scopes partial.')
if __name__=='__main__':main()
