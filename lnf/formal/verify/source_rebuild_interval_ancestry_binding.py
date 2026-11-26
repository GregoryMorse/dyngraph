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
import source_whole_rebuild_parent_post_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildParentReadReach_frame', 'LNF.Reducible.DfsD3.sourceRebuildPendingParentChainFrom_toActive', 'LNF.Reducible.DfsD3.sourceRebuildPendingParentChain_rowAncestor', 'LNF.Reducible.DfsD3.sourceRebuildPendingParentChain_openAncestor', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_openAncestorChain', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_intervalAncestry', 'LNF.Reducible.DfsD3.sourceRebuildUnfinishedPost_noPostAt', 'LNF.Reducible.DfsD3.sourceIntervalAncestry_ofFrames', 'LNF.Reducible.DfsD3.sourceRebuildNext_intervalAncestry', 'LNF.Reducible.DfsD3.sourceRebuildPop_intervalAncestry', 'LNF.Reducible.DfsD3.sourceRebuildAllocation_intervalAncestry', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_intervalAncestry', 'LNF.Reducible.DfsD3.sourceBackendSeed_intervalAncestry', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_intervalAncestry', 'LNF.Reducible.DfsD3.sourceRebuildGuardedDescend_intervalAncestry', 'LNF.Reducible.DfsD3.sourceRebuildScan_intervalAncestry']
def products():
    name = 'WHOLE_REBUILD_PARENT_POST_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildOpenAncestorChain', 'SourceRebuildEnterIntervalAncestry', 'SourceRebuildIntervalAncestryFrames', 'SourceRebuildPrepareDescendIntervalAncestry', 'SourceRebuildScanIntervalAncestry'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Fixed-vertex native rebuild transitions. Local induction hypotheses are BEFORE interval ancestry, storage, clock bounds and transition-specific native row/key/ownership domains. Actual entry derives open ancestors from BEFORE pending-parent chain and unfinished-row coverage. Guarded descent derives absent parent key from the actual unvisited guard and constructed keys. No desired AFTER premise or SourceOuterMemory. While/whole composition and reverse semantic ancestry remain open.',
        'closed_clause': 'Sixteen roots derive concrete parent reachability from suspended parent-chain reads and unfinished-row coverage, including the actual entry AFTER heap. They preserve partial-interval ancestry through actual entry/preparation, guarded fresh-child descent, exit, native next, pop, allocation and the complete actual native scan, and establish it at seed. Fresh descent adds only a previously absent parent key, preserving every existing parent path; exit uses the actual BEFORE open payload.',
        'residual': 'Next sourceRebuildWhile_intervalAncestry: induct on the actual while execution and compose checked pop/prepare/scan with existing concrete pending-parent chains and unfinished-row coverage, seed and whole rebuild. Decode interval containment to semantic parent reachability for the same caller graph/clock certificate and complete ancestry_intervals. Forward ancestry and strict parent-post ordering already hold. Reverse correspondence, sorted ordering, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_INTERVAL_ANCESTRY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild interval ancestry binding changed')
    print('Rebuild interval ancestry source binding passed; whole scopes partial.')
if __name__=='__main__':main()
