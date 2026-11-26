"""Versioned binding for actual caller registration native row domains and coverage."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_native_parent_incidence_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceCallerInsertionRegisterRun_rowKeyDomain', 'sourceCallerInsertionRegisterRun_keyCoverage', 'sourceCallerInsertionRegisterLoop_keyCoverage', 'sourceRedSeqStateRegistration_keyCoverage']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_NATIVE_PARENT_INCIDENCE_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerRegistrationKeyCoverage', 'SourceCallerConstructorRowDomains', 'SourceCallerOuterRegistration', 'SourceCallerInsertionNodes', 'SourceCallerFreshGraphSetData', 'SourceLnfMaintainedWrites']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual endpoint registration run/loop over arbitrary integer endpoints; BEFORE joint caller memory and distinct native successor/predecessor dictionaries. Run/loop coverage uses the BEFORE three-part native-key invariant only; constructor-plus-registration derives it from actual SourceRedSeqStateRun with live origin. No desired AFTER domain, semantic inverse-label assumption, SourceOuterMemory or unchanged AFTER state.',
        'closed_clause': 'Actual graph-registration stores preserve owned child/interval dictionaries by constructor role separation, actual DFS add-node extends both row domains by exactly the registered integer key, and actual LNF add-node history frames those dictionaries. Native graph rows are present at the new key and unchanged at all other keys. The three-part native coverage invariant follows through registration, both present/fresh loop branches, and actual constructor-plus-registration without initial coverage assumption in the constructor composition.',
        'residual': 'Ordinary distinct graph dictionary addresses remain explicit. Chronological insertion rejection/cleanup and all-outcome coverage, actual deletion tree-edge/isolation branches, and chronological graph/semantic-parent/label/address/root bindings remain open; native coverage alone does not supply semantic inverse-label coverage. All17 reads and whole R01/D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain partial. Correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_REGISTRATION_KEY_COVERAGE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Registration key coverage binding changed')
    print('Registration key coverage source binding passed; whole scopes partial.')
if __name__=='__main__':main()
