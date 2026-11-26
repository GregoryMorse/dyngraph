"""Versioned binding for actual rebuild clock entry/exit bounds."""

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
import source_caller_acyclic_hierarchy_binding as preceding
ROOTS = ['LNF.Reducible.DfsD3.arraySet_sourceIntervalPayloadBelow', 'LNF.Reducible.DfsD3.sourceIntervalPayloadBelowShape_mono', 'LNF.Reducible.DfsD3.sourceRebuildEnterClock_intervalPayloadBelow', 'LNF.Reducible.DfsD3.sourceRebuildPrepare_intervalPayloadBelow', 'LNF.Reducible.DfsD3.sourceRebuildExitClock_intervalPayloadBelow']
def products():
    name = 'CALLER_ACYCLIC_HIERARCHY_SOURCE_BINDING.json'
    raw = (FORMAL / name).read_bytes(); expected = preceding.products()
    require(raw == expected, 'Preceding source binding changed: ' + name)
    modules = ['SourceRebuildClockEntryBounds'] + list(json.loads(raw)['lean_modules_sha256'])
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
        'domain': 'Finite native clock primitives on maintained backend storage. Entry and exit write the input clock and conclude every stored pre/post timestamp is below input clock plus one; prepare concludes bounds at its actual nextTime. Existing BEFORE bounds and storage are induction invariants. No desired AFTER bound, SourceOuterMemory or Jungle premise.',
        'closed_clause': 'Five roots define strict interval timestamp ceilings, preserve them through actual post-slot mutation, weaken the ceiling monotonically, and prove actual entry, exit and prepare transitions preserve all interval payload bounds at their resulting clocks.',
        'residual': 'Next sourceRebuildNext_intervalPayloadBelow: use actual private11 native cursor ownership and interval-cell ownership to frame interval payloads across iterator advancement; compose descend, scan and sourceRebuildWhile_clockEntryBounds with actual time cases. Then derive parent_pre strictness and event uniqueness on the same caller layout. Jungle interval_valid, pre/post injectivity, laminarity, distinct events and ancestry_intervals remain open, as do sorted traversal, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates.',
        'whole_D3_closed': False, 'whole_snapshot_binding_closed': False,
        'physical_native_refinement_complete': False}, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'REBUILD_CLOCK_ENTRY_BOUNDS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Rebuild clock entry bounds binding changed')
    print('Rebuild clock entry bounds source binding passed; whole scopes partial.')
if __name__=='__main__':main()
