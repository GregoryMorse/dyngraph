"""Versioned binding for whole fixed-vertex insertion graph-input binding."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_deletion_graph_input_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceRedSeqInsertionRun_fixedVertex_semanticGraphInputReads', 'sourceRedSeqInsertionRun_semanticGraphInputReads']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_DELETION_GRAPH_INPUT_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerInsertionGraphInput', 'SourceCallerDeletionGraphInput', 'SourceCallerGraphInputTransition', 'SourceRedSeqInsertionCaller', 'SourceCallerInsertionGraphDomain', 'SourceInsertionCallerGraphRecovery', 'SourceCallerRejectedKeyCoverage', 'SourceCallerNativeParentIncidence']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual whole insertion at two real semantic labels in the fixed-vertex edge-update scope. BEFORE joint memory, distinct successor/predecessor dictionaries, graph domain, ordinary GraphInputReads at the actual successor dictionary. Native root additionally BEFORE predecessor endpoint reference, successor/predecessor edge-absence checks and root1-or-incident endpoint witnesses. Semantic wrapper replaces these checks/witnesses with BEFORE Configuration Jungle parent edges included in current successors, onlyRoot, root label1 and semantic requested-edge absence. No AFTER graph reads/frame, SourceOuterMemory, inverse-label assumption or enumeration-order equality.',
        'closed_clause': 'Derive actual endpoint registration skip from BEFORE GraphInputReads. Rejected insertion composes add/rollback graph-membership recovery, surviving incidence and actual cleanup skip, reconstructing current typed enumeration rather than assuming snapshot order. Success, callback irreducible error and false-positive diagnostic compose actual inserted graph reads with probe/apply or restore/crosscheck graph frames and retain the inserted edge. For every actual whole insertion outcome, derive AFTER GraphInputReads: returned false preserves semantic edge membership, every other outcome has exactly the prior edges union the requested edge. Semantic wrapper derives both native absence checks from semantic absence and reciprocal graph domain, and endpoint retention from existing Jungle parent edges. No driver continuation or callback success is assumed.',
        'residual': 'Next chronological mixed actual caller-history graph-input binding and exact semantic edge trace, with mapped semantic endpoint labels and existing BEFORE-only fixed-vertex native scopes; no intermediate AFTER-read premises. Then production of chronological parent/label/address/root bindings and legal scopes. Arbitrary multi-vertex seed, tree-edge/isolation, remaining12 reads and whole R01/D3/snapshot_binding remain partial. UF correction prepared/unapplied; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open. Logical native sets only; no allocation/hash/ABI or driver continuation/existence claim.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_INSERTION_GRAPH_INPUT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Insertion graph input binding changed')
    print('Insertion graph input source binding passed; whole scopes partial.')
if __name__=='__main__':main()
