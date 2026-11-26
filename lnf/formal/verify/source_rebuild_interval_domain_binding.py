"""Versioned binding for actual visited interval references and caller coverage."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_rebuild_real_coverage_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in [
    'sourceRebuildDescend_intervalDictionaryFrame', 'sourceRebuildScan_intervalDictionaryFrame',
    'sourceRebuildPrepare_visitedIntervalDomain', 'sourceRebuildWhile_visitedIntervalDomain',
    'sourceRebuildWhile_visitedIntervalReferences', 'sourceWholeRebuild_visitedIntervalReferences',
    'sourceRedSeqRegistration_wholeRebuildIntervalReferences']]
def products():
    name = 'CALLER_REBUILD_REAL_COVERAGE_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceWholeRebuildIntervalDomain', 'SourceRebuildVisitedIntervalDomain',
               'SourceRebuildIntervalDictionaryFrames'] + list(json.loads(raw)['lean_modules_sha256'])
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'domain': 'Actual finite preparation/scan/while/whole rebuild. Loop starts with maintained backend storage, typed visited set and BEFORE visited interval-key domain. Actual setup/default seed derive storage and empty visited domain; actual whole rebuild return allocation preserves references and ownership. Caller composition derives input domains and visitation from actual initialization, registration, chronological seed edges, singleton source allocation, injective root1/virtual0 labels and fixed vertex coverage. No AFTER coverage/reads, SourceOuterMemory or completed timestamp premise.',
        'closed_clause': 'Actual scan preserves the entire interval dictionary through iterator advance, tree node/edge descent, tuple pushes and exit timestamp writes. Executed entry allocates/stores its interval reference; old keys survive actual visited insertion, allocation, other-key dictionary updates and reverse writes. Actual while induction preserves interval-key presence for every visited integer label. Maintained timestamp ownership turns each lookup into an owned interval-list reference. Actual setup empty visitation and whole rebuild return allocation compose the domain; audited actual caller real visitation gives an owned interval reference for every in-scope real vertex.',
        'residual': 'This proves references and ownership, not interval-array payload length or completed integer posts. Entry exit-slot is None; executed exit/pending completion and payload preservation remain necessary. Next sourceRebuildWhile_intervalPayloadShape derives the two-slot integer/None-or-integer payload from actual entry and exit, with actual frame induction. Native child/parent row domains require descent/pending provenance. Jungle/parent/clock semantic correspondence, sorted traversal, remaining12, whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_INTERVAL_DOMAIN_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild interval domain binding changed')
    print('Rebuild interval domain source binding passed; whole scopes partial.')
if __name__=='__main__':main()
