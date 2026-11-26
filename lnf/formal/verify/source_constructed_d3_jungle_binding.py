"""Versioned binding for constructed native outer Jungle and actual D3 guard preservation."""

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
import source_whole_rebuild_interval_ancestry_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedOuterJungleHeap', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedOuterJungle', 'LNF.Reducible.DfsD3.sourceInsertionLiteral_nonAdopting_jungleMemory', 'LNF.Reducible.DfsD3.sourceDeletionLiteral_nonTree_jungleMemory', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedD3JungleGuards']
def products():
    name = 'WHOLE_REBUILD_INTERVAL_ANCESTRY_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceCallerConstructedOuterJungleHeap', 'SourceCallerConstructedOuterJungle', 'SourceDfsGuardJunglePreservation', 'SourceCallerConstructedD3JungleGuards'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Actual root1 initialization/registration, chronological seed edges, source allocation and finite native order=None rebuild, fixed vertices, injective labels and covered semantic nodes. Guard preservation uses ordinary BEFORE memory/Jungle correspondence, derives AFTER memory from executed guards and fresh allocation, and is specialized to the constructed certificate without assuming SourceOuterMemory or desired AFTER state. Later accepted-update/restore legal histories, sorted order and whole caller binding remain separate.',
        'closed_clause': 'Five roots bind all eight Jungle laws to the same actual constructed native hierarchy, clock, graph, returned tuple and literal environment. Actual non-adopting insertion and non-tree deletion preserve that Jungle correspondence, SourceOuterMemory, the semantic tree and every existing object/attribute/subscript, including interval/reverse values, keys, absence and alias-visible contents. Non-adoption is the actual final parent-read inequality; deletion uses the Jungle parent inequality and excludes an arbitrary active suffix by the literal guard.',
        'residual': 'Next sourceCaptureInsertionRestore_currentJungle: reuse actual capture/probe/restore original-data and graph-frame results; derive fresh child/interval row layouts from restored snapshot dictionary reads, retaining the saved semantic tree/Jungle/clock and literal caller operands without desired AFTER reads. Review all17 current-read clauses for that restored entry. Whole legal-history closure, sorted ordering, snapshot caller binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'CONSTRUCTED_D3_JUNGLE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild interval ancestry binding changed')
    print('Constructed D3 Jungle source binding passed; whole scopes partial.')
if __name__=='__main__':main()
