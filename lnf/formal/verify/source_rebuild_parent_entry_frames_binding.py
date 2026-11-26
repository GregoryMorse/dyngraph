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
import source_rebuild_parent_entry_ordering_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceRebuildExitClock_entryAt_iff', 'LNF.Reducible.DfsD3.sourceRebuildNext_entryAt_iff', 'LNF.Reducible.DfsD3.sourceRebuildPop_entryAt_iff', 'LNF.Reducible.DfsD3.sourceParentEntryOrder_ofFrames', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_parentEntryOrder', 'LNF.Reducible.DfsD3.sourceRebuildNext_parentEntryOrder', 'LNF.Reducible.DfsD3.sourceRebuildPop_parentEntryOrder', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_otherEntryAt_iff', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_parentEntryOrder', 'LNF.Reducible.DfsD3.sourceRebuildEmptyChildRow_noOutgoing', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_parentEntryOrder']
def products():
    name = 'REBUILD_PARENT_ENTRY_ORDERING_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildParentEntryFrames'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Actual maintained native BEFORE storage and executed exit, iterator, pop, enter or prepare transitions. Exit and fresh preparation reuse existing payload clock bounds; native cursor/stack/visited ownership excludes aliases. Fresh preparation requires only BEFORE no outgoing parent edge when pre=None, derivable from empty child data and reverse incidence. No desired AFTER reads, ordering or SourceOuterMemory premise. Existing-parent ordering is conditional on actual entry rows; full row coverage remains a separate constructed caller result.',
        'closed_clause': 'Eleven roots define entry observations and universal existing-parent entry ordering, prove exact entry equivalences for actual exit/iterator/pop and other-key entry, preserve ordering through those transitions, and compose fresh entry with cursor allocation into actual preparation. Empty child rows plus reverse incidence derive the fresh node no-outgoing condition.',
        'residual': 'Next sourceRebuildDescend_parentEntryOrder: derive the fresh child interval absence from the actual visited guard and interval/visited key invariant; combine exact parent dictionary overwrite and interval frames with existing ordering. Then compose actual scan/while with pending fresh-node empty-row invariants and decode paper parent_strict on completed caller rows. Injectivity, laminarity, distinct events, ancestry_intervals, reverse correspondence, sorted traversal, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_PARENT_ENTRY_FRAMES_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Parent entry frames binding changed')
    print('Parent entry frames source binding passed; whole scopes partial.')
if __name__=='__main__':main()
