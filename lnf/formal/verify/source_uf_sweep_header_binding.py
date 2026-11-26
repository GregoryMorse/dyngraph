"""Actual UF header/while, including its additional worklist membership guard."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import ast,hashlib,json,re
from source_uf_sweep_prefix_memory_binding import products as prefix_products
from source_offline_crosscheck_binding import DSU_TEMPLATES
from source_dfs_d3_binding import FORMAL,REPO,digest,require
HEADER='''def modeled():
    loopBody = set()
    worklist = {lp.find(y) for y in pred[w] if dfs.do_isBackEdge(dfs_tree, dfs_int, y, w)}
    if w in worklist:
        worklist.remove(w)
        looptype[w] = SELF
    if len(worklist) != 0:
        looptype[w] = REDUCIBLE
    while len(worklist) != 0:
        x = worklist.pop()
        loopBody.add(x)
        for z in pred[x]:
            if z == x or dfs.do_isBackEdge(dfs_tree, dfs_int, z, x): continue
            zprime = lp.find(z)
            if not dfs.do_isAncestor(dfs_int, w, zprime): raise ValueError("Irreducible")
            if not zprime in loopBody and zprime != w and not zprime in worklist:
                worklist.add(zprime)
'''
DFS='''def do_isBackEdge(dfs_tree, dfs_int, x, y): return dfs_tree.pred[y] != x and do_isAncestor(dfs_int, y, x)
def do_isAncestor(dfs_int, x, y): return range_subsetof(dfs_int[y], dfs_int[x])
def range_subsetof(r1, r2): return r1[0] >= r2[0] and r1[1] <= r2[1]
'''
def products():
    prior=prefix_products();path=FORMAL/'UF_SWEEP_PREFIX_MEMORY_SOURCE_BINDING.json'
    require((json.dumps(prior,indent=2)+'\n').encode()==path.read_bytes(),'Prior prefix private-memory binding changed')
    sources=[REPO/'lnf/lnf_inc_unionfind.py',FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py',REPO/'graph.py',REPO/'dfs.py',REPO/'lnf/lnf_common.py']
    hashes={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    expected=[digest(n) for n in ast.parse(HEADER).body[0].body];sweeps=[]
    for p in sources[:2]:
        sweep=next(n for n in ast.parse(p.read_bytes()).body if isinstance(n,ast.FunctionDef) and n.name=='_full_uf_sweep')
        require(isinstance(sweep.body[4],ast.For),'Actual sweep outer loop changed')
        require([digest(n) for n in sweep.body[4].body[2:7]]==expected,'Actual UF header/while changed')
        sweeps.append(sweep)
    dsu=next(n for n in ast.parse(sources[2].read_bytes()).body if isinstance(n,ast.ClassDef) and n.name=='DisjointSet')
    methods={n.name:n for n in dsu.body if isinstance(n,ast.FunctionDef)}
    for name in ['find','_find_internal']:
        require(digest(methods[name])==digest(ast.parse(DSU_TEMPLATES[name]).body[0]),'Actual DSU find changed: '+name)
    dfs={n.name:n for n in ast.parse(sources[3].read_bytes()).body if isinstance(n,ast.FunctionDef)}
    for expected_helper in ast.parse(DFS).body:
        require(digest(dfs[expected_helper.name])==digest(expected_helper),'DFS helper changed: '+expected_helper.name)
    constants=ast.parse('NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF = 0, 1, 2, 3').body[0]
    require(any(digest(n)==digest(constants) for n in ast.parse(sources[4].read_bytes()).body),'UF constants changed')
    module=FORMAL/'LNF/Reducible/SourceUfSweepHeader.lean';raw=module.read_bytes()
    require('SourceUfSweepWorkLoopRun self pred tree intervals body work head classified after accepted' in raw.decode(),'Header must use actual UF work loop')
    require(hashes=={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},'Sources changed during binding')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'reused_prefix_memory_leaf_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'source_sha256':hashes,'modeled_header_statements_ast_sha256':expected,'unmodeled_outer_prefix_ast_sha256':[digest(n) for n in sweeps[0].body[4].body[:2]],'unmodeled_union_ast_sha256':digest(sweeps[0].body[4].body[7]),'unmodeled_return_ast_sha256':[digest(n) for n in sweeps[0].body[5:]],'lean_modules_sha256':{module.name:hashlib.sha256(raw).hexdigest()},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'Actual UF header scratch allocation/comprehension, SELF removal/type write, REDUCIBLE type write and general nested work loop, including extra not-in-worklist guard and ValueError escape. Derive private closure/body freshness from BEFORE memory and fresh lp/types, immediately composed with actual prefix to derive premises.','residual':'Outer skip/traversal, loopParent writes and ordered unions, return tuple/rebuild counters, semantic loop correctness, totality/physical iteration, recursive source gate, whole D3/caller/snapshot and both papers remain open.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf'}
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_SWEEP_HEADER_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(raw==path.read_bytes(),'UF header finite binding stale')
    print('Finite actual UF header/while binding checked; outer unions/results and recursive gate remain open.')
