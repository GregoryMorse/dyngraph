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
import source_whole_rebuild_parent_exit_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildParentPostProgress_ofFrames', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_parentPostProgress', 'LNF.Reducible.DfsD3.sourceRebuildNext_parentPostProgress', 'LNF.Reducible.DfsD3.sourceRebuildPop_parentPostProgress', 'LNF.Reducible.DfsD3.sourceRebuildAllocation_parentPostProgress', 'LNF.Reducible.DfsD3.sourceBackendSeed_parentPostProgress', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_parentPostProgress', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_parentPostProgress', 'LNF.Reducible.DfsD3.sourceRebuildGuardedDescend_parentPostProgress']
def products():
    name = 'WHOLE_REBUILD_PARENT_EXIT_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildParentPostProgress', 'SourceRebuildPrepareParentPostProgress', 'SourceRebuildDescendParentPostProgress'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Fixed-vertex native rebuild transitions. Local preservation takes BEFORE storage, parent dictionary/row domains, parent-post progress and the transition-specific ownership, clock-bound, visited/key and active-parent hypotheses. Seed establishes progress directly. Actual transitions derive the AFTER invariant; no desired AFTER premise or SourceOuterMemory. Scan/while/whole composition, final parent-post containment and ancestry are not yet proved.',
        'closed_clause': 'Nine roots establish parent-post progress from actual seed and preserve it through native next, pop, allocation, entry/preparation, guarded descent and exit writes: every completed child with an integer parent has an unfinished parent or a strictly later parent post stamp. Fresh-child exclusion uses the actual unvisited guard, constructed keys and interval/visited correspondence; exit uses BEFORE active-parent openness and clock bounds.',
        'residual': 'Next sourceRebuildScan_parentPostProgress: induct on actual scan; frame interval/visited keys, parent-chain reads and open rows through native next, use guarded descent for fresh children and derive BEFORE active-parent openness for actual exit from initialized pending rows. Compose prepare/while/whole and eliminate unfinished parents at termination for strict parent-post containment; prove both ancestry_intervals directions. Reverse correspondence, sorted ordering, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_PARENT_POST_PROGRESS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild parent-post progress binding changed')
    print('Rebuild parent-post progress source binding passed; whole scopes partial.')
if __name__=='__main__':main()
