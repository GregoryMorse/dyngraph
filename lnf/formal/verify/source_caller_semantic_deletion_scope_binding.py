"""Versioned binding for semantic native deletion scope and actual edge-row binding."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_mixed_row_domains_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceCallerNativeParent_nonTreeGuard_iff', 'sourceProtectedDeletionDomain_semantic', 'sourceRedSeqDeletionRun_semantic_firstFiveReads', 'sourceCallerEdgeRun_semanticRows']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_MIXED_ROW_DOMAINS_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerSemanticDeletionScope', 'SourceCallerMixedRowDomains', 'SourceCallerNativeParentIncidence', 'SourceCallerGraphDomainEdge', 'SourceDfsNativeGraphSets', 'SourceDfsCallerEdgeData']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'BEFORE actual native parent read bound to semantic Jungle parent under injective graph labels. Semantic deletion scope additionally uses BEFORE joint memory and graph domain, actual GraphInputReads at the successor dictionary address, semantic Jungle edge encoding and unique root with rootLabel1, literal parent-field read, and semantic non-tree condition. Native row uniqueness comes from graph domain, and native non-tree guard is derived. Whole deletion first-five composition uses ordinary BEFORE field/type/coverage/virtual0 bindings and actual call, all outcomes. Edge-row result uses BEFORE memory/domain/GraphInputReads and actual paired add/remove/discard at two real semantic vertices, with no semantic non-tree condition. No AFTER reads/frame or SourceOuterMemory.',
        'closed_clause': 'Injective native label encoding makes the actual integer non-tree guard equivalent to semantic parent non-tree. Semantic parent edges and unique real root derive surviving endpoint incidence excluding the removed edge; graph domain supplies native row uniqueness, producing protected deletion scope without native retention/guard premises. Compose this scope with actual whole deletion and mixed first-five result, deriving current reads in all modeled outcomes. Actual paired edge edit preserves every real semantic graph row reference and derives the exact semantic membership add/delete law for every pair of real vertices. Native set enumeration may change; no ordered successor-list equality is asserted.',
        'residual': 'Next reconstruct actual AFTER GraphInputReads successor lists in the current native set enumeration using actual row typing, all-integer membership law and finite preimages under injective labels; then bind whole caller graph transitions. Chronological parent/graph/label/address/root binding and scope production, arbitrary multi-vertex seed initialization, tree-edge/isolation, remaining12 reads and whole R01/D3/snapshot_binding remain open. UF correction prepared/unapplied; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain partial; driver error/diagnostic continuation/existence is not inferred.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_SEMANTIC_DELETION_SCOPE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Semantic deletion scope binding changed')
    print('Semantic deletion scope source binding passed; whole scopes partial.')
if __name__=='__main__':main()
