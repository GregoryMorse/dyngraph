"""Versioned binding for accepted source caller computed DFS layout through probe and apply."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, ast, hashlib, json
from pathlib import Path
from source_dfs_d3_binding import FORMAL, REPO, require, FROZEN, digest
# Preload an immutable ancestor to keep Python import nesting bounded.
# All original recursive products/equality guards still execute below.
import source_caller_root1_key_binding
import source_rebuild_existing_rows_binding
import source_caller_insertion_semantic_layout_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceLnfInsertionCallbackRun_currentOuterMemory', 'LNF.Reducible.DfsD3.sourceRedSeqInsertionProbeRun_acceptedCurrentSemanticLayout', 'LNF.Reducible.DfsD3.sourceRedSeqInsertionRun_acceptedCurrentSemanticLayout']
def products():
    name = 'CALLER_INSERTION_SEMANTIC_LAYOUT_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRedSeqInsertionComputedLayout'] + list(json.loads(raw)['lean_modules_sha256'])
    dfsRaw=(REPO/'dfs.py').read_bytes()
    require(hashlib.sha256(dfsRaw).hexdigest()==FROZEN['dfs.py'],'Frozen DFS source changed')
    functions={n.name:n for n in ast.parse(dfsRaw).body if isinstance(n,ast.FunctionDef)}
    insertionNames=[a.arg for a in functions['do_inc_add_edge_dfs'].args.args]
    deletionNames=[a.arg for a in functions['do_dec_remove_edge_dfs'].args.args]
    require(insertionNames==['succ','dfs_tree','dfs_int','dfs_revint','x','y'],'Insertion parameter binding differs')
    require(deletionNames==['succ','pred','dfs_tree','dfs_int','dfs_revint','x','y'],'Deletion parameter binding differs')
    callerRaw=(REPO/'lnf/lnf_verify.py').read_bytes()
    require(hashlib.sha256(callerRaw).hexdigest()=='1bf2a30c04db4af315e9c05901ccf92c7c2f2f7c29ddaebc96556cdc3cd3a094','Frozen caller changed')
    timing=next(n for n in ast.parse(callerRaw).body if isinstance(n,ast.FunctionDef) and n.name=='timing_inc_dec_reducible_lnf')
    template=ast.parse('lambda x, y, root, succ, pred, data, _: dfs.do_inc_add_edge_dfs(succ, data[0], data[1], data[2], x, y)',mode='eval').body
    require(any(isinstance(n,ast.Lambda) and digest(n)==digest(template) for n in ast.walk(timing)),'Literal reducible DFS caller operands differ')
    return (json.dumps({'schema_version': 1, 'claim_id': 'red:inline:dfs_d3',
        'shared_dependency': 'red:inline:snapshot_binding',
        'checked_predecessors_sha256': {name: hashlib.sha256(raw).hexdigest()},
        'lean_modules_sha256': {m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in modules},
        'proof_roots': ROOTS,
        'literal_insertion_parameters': insertionNames, 'literal_deletion_parameters': deletionNames,
        'literal_caller_lambda_ast_sha256': digest(template), 'literal_caller_source_sha256': hashlib.sha256(callerRaw).hexdigest(),
        'domain': 'Fixed semantic vertices. Ordinary BEFORE joint caller memory and actual accepted source execution. The execution datatype includes an existential BEFORE Jungle/read witness at DFS entry; this theorem reuses it and does not derive its legal-history availability or identify it with an earlier operation. The callback helper uses BEFORE computed outer memory and five address alignments, and derives final memory from actual owned-region frames and maintained storage. No repaired-Jungle validity or verdict correctness is asserted.',
        'closed_clause': 'Three roots derive full computed DFS outer memory through actual LNF callbacks, accepted snapshot/DFS/false-mode probe, and complete returned-true registration/edge-insertion/probe/true-mode apply. The output shares the actual DFS semantic witness, labels and five addresses and represents its computed tree/clock on the final caller heap. Actual intermediate capture and source chronology are exposed; no desired AFTER memory is supplied.',
        'residual': 'Next sourceRedSeqInsertionRun_acceptedNextCallerMemory: unpack the computed-layout witness, read next operands from the actual final caller tuple, rebind the same computed outer memory for chosen semantic endpoints, and compose sourceDeletionLiteral_nativeNonTree_outerMemory/allFields. Then bind common semantic-node/label identity across successive actual calls and derive the DFS-entry Jungle/read witness from legal history. Initial rooted validity, accepted/deletion semantic correctness and mixed histories remain open. Whole R01/D3/snapshot_binding, UF correction prepared/unapplied, sorted rebuild, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CALLER_INSERTION_COMPUTED_LAYOUT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild interval ancestry binding changed')
    print('Caller insertion computed layout source binding passed; whole scopes partial.')
if __name__=='__main__':main()
