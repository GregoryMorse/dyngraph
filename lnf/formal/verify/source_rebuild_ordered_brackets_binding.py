"""Versioned binding for actual native pending-row entry ordering transitions."""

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
import source_whole_rebuild_entry_order_rows_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.sourceIntervalEntryAt_functional', 'LNF.Reducible.DfsD3.sourceRebuildUnfinishedPost_entry', 'LNF.Reducible.DfsD3.sourceRebuildOrderedBrackets_ofFrames', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_orderedBrackets', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_orderedBrackets', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_orderedBrackets']
def products():
    name = 'WHOLE_REBUILD_ENTRY_ORDER_ROWS_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildOrderedBrackets', 'SourceRebuildEnterOrderedBrackets'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Actual finite native order=None clock/preparation transitions in fixed-vertex scope. BEFORE storage ownership, timestamp bounds and the bracket induction invariant; exit additionally uses actual active unfinishedness, initialized pending rows, unfinished-post coverage and active-after ordering. The invariant is an explicit BEFORE induction hypothesis, not yet derived for the whole run. Every conclusion follows actual source writes/frames, without desired AFTER reads, Jungle or SourceOuterMemory premises. No whole-rebuild laminarity or termination claim.',
        'closed_clause': 'Six roots define the exact completed-interval laminarity/open-entry exclusion invariant, derive deterministic entry observations, and prove frame transport plus actual exit, fresh entry and native preparation preservation. Exit uses unfinished coverage, initialized suspended rows and active-after ordering to place every remaining open entry before the closing entry. Prior closed intervals either precede or lie inside the new completed interval. Fresh entry lies after old closed endpoints by clock bounds.',
        'residual': 'Next sourceRebuildScan_orderedBrackets: preserve the bracket invariant through actual native next and descent frames; derive exit prerequisites from initialized key rows, unfinished coverage and active-after order. Compose existing clock bounds, pop/preparation frames, open rows and exact pending entry-order history through while/whole rebuild; derive the empty-seed invariant and decode interval_laminar. Ancestry_intervals, reverse correspondence, sorted ordering, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_ORDERED_BRACKETS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Native ordered brackets binding changed')
    print('Native ordered brackets source binding passed; whole scopes partial.')
if __name__=='__main__':main()
