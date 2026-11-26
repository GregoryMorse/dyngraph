"""Versioned binding for actual native rebuild parent-post progress transitions."""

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
import source_rebuild_parent_post_progress_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildScan_parentPostProgress', 'LNF.Reducible.DfsD3.sourceRebuildWhile_parentPostProgress', 'LNF.Reducible.DfsD3.sourceWholeRebuild_parentPostProgress', 'LNF.Reducible.DfsD3.sourceWholeRebuild_parentPostStrict', 'LNF.Reducible.DfsD3.graphHierarchy_clockParentPostStrict', 'LNF.Reducible.DfsD3.parentClock_ancestryForward', 'LNF.Reducible.DfsD3.sourceRedSeqRegistration_constructedParentPostStrict']
def products():
    name = 'REBUILD_PARENT_POST_PROGRESS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildScanParentPostProgress', 'SourceRebuildWhileParentPostProgress', 'SourceWholeRebuildParentPostProgress', 'SourceCallerConstructedParentPostStrict'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Actual finite native order=None whole rebuild in fixed-vertex scope from BEFORE StorageLive, GraphCellRegistry and actual execution. The caller uses actual root1 registration, seed edges and source allocation with existing label injection/coverage. Loop frontiers, interval/visited keys, parent chains, open rows and clock bounds are derived from seed/transitions. No desired AFTER premise or SourceOuterMemory. Reverse ancestry and arbitrary legal-history propagation remain open.',
        'closed_clause': 'Seven roots compose parent-post progress through actual native scan, pop/prepare/while and whole rebuild. Actual termination excludes unfinished parents, yielding strict final parent-post ordering. The same graph/clock caller certificate now includes strict semantic parent-post ordering and the forward ancestry_intervals implication, proved by induction on actual semantic parent reachability.',
        'residual': 'Next sourceRebuildEnterClock_openAncestorChain: derive that every unfinished interval row is an ancestor of the newly entered row through the actual pending parent chain; preserve the relation through actual scan/while. Use this history to prove interval containment implies parent reachability and finish ancestry_intervals for the constructed caller certificate. Forward ancestry and strict parent-post ordering are closed in the exact native domain. Reverse correspondence, sorted ordering, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'WHOLE_REBUILD_PARENT_POST_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Whole rebuild parent-post order binding changed')
    print('Whole rebuild parent-post order source binding passed; whole scopes partial.')
if __name__=='__main__':main()
