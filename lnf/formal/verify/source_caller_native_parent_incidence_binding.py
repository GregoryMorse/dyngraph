"""Versioned binding for semantic parent edges and native surviving incidence."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_deletion_protected_coverage_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceCallerNativeParent_incoming', 'sourceCallerNativeParent_nonTreeGuard', 'sourceCallerNativeParent_survivingIncidence', 'sourceCallerNativeParent_outerReads_survivingIncidence']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_DELETION_PROTECTED_COVERAGE_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerNativeParentIncidence', 'SourceCallerDeletionProtectedCoverage', 'SourceDfsGraphInputTags', 'SourceDfsJointOuter', 'SourceCallerGraphDomain']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'BEFORE joint caller memory and actual native graph domain, Configuration semantic Jungle, GraphInputReads over injective Option-vertex labels with virtual none, exact graph dictionary address binding, and semantic graph-edge membership encoding. Unique real root parent-none property. Literal native target-parent lookup distinct from source label plus ordinary SourceOuterReads parent projection equal to jungleSourceParent. No SourceOuterMemory, desired AFTER state, inverse native-label coverage, or assumed retained incidence.',
        'closed_clause': 'Semantic real Jungle parent edges encode actual native successor-set membership; actual reciprocal graph rows derive predecessor membership. Literal native parent lookup derives semantic non-tree guard. Jungle strict parent order forbids source self-parent even for self-loop deletion, while target non-tree guard supplies an incoming edge distinct from the removed edge. Unique-root property supplies real parents for both non-root endpoints. Ordinary outer parent reads bind this proof directly to the source parent projection, deriving all protected cleanup surviving-incidence inputs.',
        'residual': 'Chronological construction/preservation of BEFORE Configuration graph-edge encoding, unique-root and native semantic-parent/address bindings remains open; these are ordinary explicit BEFORE inputs here. Fresh actual caller registration coverage and whole chronological first-five read composition remain necessary for R01. Tree-edge/isolation cases, all17 reads, whole D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain partial. Correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_NATIVE_PARENT_INCIDENCE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Native parent incidence binding changed')
    print('Native parent incidence source binding passed; whole scopes partial.')
if __name__=='__main__':main()
