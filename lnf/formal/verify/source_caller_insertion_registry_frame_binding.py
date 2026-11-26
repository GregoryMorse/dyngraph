"""Versioned concrete caller insertion registry dictionary frame binding."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_dfs_suffix_dictionary_frame_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceCallerInsertionDfsRun_registryDictionaryFrame', 'sourceRedSeqInsertionProbeRun_registryDictionaryFrame', 'sourceRedSeqInsertionRun_fixedVertex_acceptedRegistryFrame']]
def products():
    predecessors = {}
    for name, checker in [('DFS_SUFFIX_DICTIONARY_FRAME_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerInsertionRegistryFrame', 'SourceCallerInsertionDfs', 'SourceRedSeqInsertionProbe', 'SourceRedSeqInsertionCaller', 'SourceCallerFixedVertexEntry']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual concrete SourceCallerInsertionDfsRun with BEFORE CallerGraphStorage; actual SourceRedSeqInsertionProbeRun with BEFORE SourceJointCallerMemory, either verdict; actual whole SourceRedSeqInsertionRun with BEFORE joint memory and both endpoints already present in native graph successors, outcome returned true or irreducibleError. Fixed-vertex edge-update scope. No desired AFTER frame, SourceOuterMemory input, or equality between independent probe and apply callbacks.',
        'closed_clause': 'Concrete execute adapter rewrites actual address bindings and derives whole child/interval dictionary equality. Actual snapshot capture, DFS call and false-mode callback compose to preserve both native dictionary objects through probe. Existing-endpoint registration is forced to skip; edge-set insertion, actual probe and independent apply callback compose to preserve both dictionaries through accepted and apply-error whole insertion branches. Every present and absent native dictionary key is protected.',
        'residual': 'Rejected insertion cleanup and false-positive restore branches are outside this new whole-call lemma. Chronological native graph key-coverage composition, fresh registration, accepted deletion/cleanup incidence and semantic-node address layout remain necessary for R01 first-five reads. All17 reads, whole D3/snapshot_binding, UF constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open or partial. Correction prepared/unapplied.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_INSERTION_REGISTRY_FRAME_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Caller insertion registry-frame binding changed')
    print('Concrete caller insertion registry-frame binding passed; whole scopes partial.')
if __name__=='__main__':main()
