"""Versioned binding for semantic BEFORE guard production and constructor domain review."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, require
import source_caller_chronological_graph_input_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.' + name for name in ['sourceCallerInsertion_semanticNativeGuards', 'sourceSemanticJungleCallsDomain_nativeScope', 'sourceRedSeqStateRun_jungleCalls_firstFiveGraphReads', 'sourceRedSeqStateRun_initialGraphReads_subsingleton']]
def products():
    predecessors = {}
    for name, checker in [('CALLER_CHRONOLOGICAL_GRAPH_INPUT_SOURCE_BINDING.json', preceding)]:
        raw = (FORMAL / name).read_bytes(); expected = checker.products()
        if isinstance(expected, dict) and all(isinstance(p, Path) for p in expected):
            for product, payload in expected.items():
                require(product.read_bytes() == payload, 'Preceding source/template changed: ' + str(product))
            expected = expected[FORMAL / name]
        elif isinstance(expected, dict): expected = (json.dumps(expected, indent=2) + '\n').encode()
        require(raw == expected, 'Preceding source binding changed: ' + name)
        predecessors[name] = hashlib.sha256(raw).hexdigest()
    modules = ['SourceCallerSemanticGuardProduction', 'SourceCallerChronologicalGraphInput', 'SourceCallerInsertionGraphInput', 'SourceCallerSemanticDeletionScope', 'SourceCallerNativeParentIncidence', 'SourceCallerRootGraph', 'SourceRedSeqStateConstructor', 'SourceCallerRegistrationKeyCoverage']
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3', 'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': predecessors,
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules}, 'proof_roots': ROOTS,
        'domain': 'Actual fixed-vertex event-indexed calls carry BEFORE semantic Jungle parent edges included in the chronological edge relation, onlyRoot at fixed root label1 and semantic insertion-edge absence. Deletion additionally actual BEFORE parent field/read, semantic parent binding and non-tree guard. Initial ordinary GraphInputReads/memory/domain/nonalias and initial semantic-edge equivalence; every later graph read is internally reconstructed. C at each stage is ordinary semantic BEFORE data; source preservation of whole Jungle correspondence is not proved here. Root1 constructor specialization retains initial GraphInputReads/address/virtualLabel0. Kernel scope review proves that this immediate initial GraphInputReads implies V subsingleton, so it cannot cover a multi-vertex seed. No intermediate AFTER certificate or SourceOuterMemory.',
        'closed_clause': 'Derive predecessor reference and both native insertion absence checks from semantic edge absence and reciprocal graph domain, and endpoint retention from Jungle parent edges. Induct actual semantic event-indexed sequence, derive native insertion/deletion BEFORE scope, intermediate graph reads and exact semantic trace/fold from actual outcomes. Derive protected deletion guard using actual parent reads and semantic non-tree status. Compose same scope with constructor first-five fields/reference clauses. Kernel-prove that graph reads immediately after root-only constructor imply every real label is1 and therefore all real vertices equal; explicitly delimit prior constructor compositions rather than claiming multi-vertex coverage.',
        'residual': 'Immediate finite necessary seed dependency: sourceCallerInsertionRegisterLoop_emptyGraph, proving actual registration preserves empty successor/predecessor rows from root-only constructor using freshSets/otherKeys/oldSets and loop induction. Then derive actual registered semantic-node graph addresses/GraphInputReads and compose existing registered key coverage with chronological first-five reads. Whole Jungle/parent correspondence and semantic guard data production, remaining12 reads, whole R01/domain review/D3/snapshot_binding remain open. UF correction prepared/unapplied; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates remain open. No unrelated node APIs, physical layers, full audit or driver-continuation claim.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False, 'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_SEMANTIC_GUARD_PRODUCTION_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Semantic guard production binding changed')
    print('Semantic guard production source binding passed; whole scopes partial.')
if __name__=='__main__':main()
