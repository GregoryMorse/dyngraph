"""Versioned binding for actual parent entry preservation and preparation."""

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
import source_rebuild_parent_entry_frames_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildEnterClock_intervalVisitedKeys', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_intervalVisitedKeys', 'LNF.Reducible.DfsD3.sourceRebuildWhile_intervalVisitedKeys', 'LNF.Reducible.DfsD3.sourceBackendSeed_intervalVisitedKeys', 'LNF.Reducible.DfsD3.sourceRebuildFreshGuard_intervalAbsent', 'LNF.Reducible.DfsD3.sourceRebuildScan_intervalVisitedKeys', 'LNF.Reducible.DfsD3.sourceWholeRebuild_intervalVisitedKeys', 'LNF.Reducible.DfsD3.sourceRebuildNext_intervalVisitedKeys', 'LNF.Reducible.DfsD3.sourceRebuildDescend_parentDictionary', 'LNF.Reducible.DfsD3.sourceRebuildDescend_entryAt_iff', 'LNF.Reducible.DfsD3.sourceRebuildDescend_parentEntryOrder', 'LNF.Reducible.DfsD3.sourceRebuildGuardedDescend_parentEntryOrder', 'LNF.Reducible.DfsD3.sourceRebuildScan_parentEntryOrder']
def products():
    name = 'REBUILD_PARENT_ENTRY_FRAMES_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildIntervalVisitedKeys', 'SourceRebuildDescentEntryOrder', 'SourceRebuildScanEntryOrder'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Actual maintained BEFORE storage, native tree/dictionary/list rows and executed source transitions. The scan uses actual owned cursor/stack, typed visited set, existing constructed-key frontier and root visitation; interval/visited and timestamp-bound invariants are BEFORE predicates propagated by actual transitions. Fresh child absence follows the executed guard. No desired AFTER reads/order or SourceOuterMemory premise. Whole reverse key domain derives from actual empty seed and finite rebuild, for either represented traversal mode; whole parent ordering remains native-only and incomplete.',
        'closed_clause': 'Thirteen roots derive interval-row implies visited through actual entry, preparation, iterator, scan, seed, while and whole rebuild; the actual unvisited guard implies fresh interval absence. Exact executed parent overwrite and interval entry frames preserve parent entry ordering through guarded descent. Induction over the complete native scan closes ordering for visited skips, fresh descent and exhausted exit.',
        'residual': 'Next sourceRebuildWhile_parentEntryOrder: introduce SourceRebuildParentVisited (every actual parent edge has a visited parent), preserve it through native writes and derive fresh-preparation noOutgoing from pending unvisited provenance. Compose actual pop/prepare/scan/while and empty seed, then decode paper parent_strict on completed caller rows. Injectivity, laminarity, distinct events, ancestry_intervals, reverse correspondence, sorted ordering, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_SCAN_ENTRY_ORDER_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Native scan entry ordering binding changed')
    print('Native scan entry ordering source binding passed; whole scopes partial.')
if __name__=='__main__':main()
