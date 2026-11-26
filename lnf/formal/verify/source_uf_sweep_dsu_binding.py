"""Finite binding of actual UF sweep DSU call and native constructor."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import ast,hashlib,json,re
from source_uf_sweep_seed_binding import products as seed_products
from source_dfs_d3_binding import FORMAL,REPO,digest,require
CONSTRUCTOR="""def __init__(self, items=None):
    self.djs_forest = dict()
    if not items is None:
        for x in items:
            self.djs_forest[x] = DisjointSet.DisjointSetItem(x)
"""
ITEM="""def __init__(self, x):
    self.value = x
    self.parent = self
    self.rank = 0
"""
def products():
    prior=seed_products();prior_path=FORMAL/'UF_SWEEP_SEED_SOURCE_BINDING.json'
    require((json.dumps(prior,indent=2)+'\n').encode()==prior_path.read_bytes(),'Prior sweep seed binding changed')
    paths=[REPO/'lnf/lnf_inc_unionfind.py',FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py',REPO/'graph.py']
    hashes={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    expected=ast.parse('lp = graph.DisjointSet(pred.keys())').body[0];sweeps=[]
    for path in paths[:2]:
        sweep=next(n for n in ast.parse(path.read_bytes()).body if isinstance(n,ast.FunctionDef) and n.name=='_full_uf_sweep')
        require(digest(sweep.body[3])==digest(expected),'Actual DSU call changed')
        sweeps.append(sweep)
    graph=ast.parse(paths[2].read_bytes())
    dsu=next(n for n in graph.body if isinstance(n,ast.ClassDef) and n.name=='DisjointSet')
    constructor=next(n for n in dsu.body if isinstance(n,ast.FunctionDef) and n.name=='__init__')
    item=next(n for n in dsu.body if isinstance(n,ast.ClassDef) and n.name=='DisjointSetItem')
    item_init=next(n for n in item.body if isinstance(n,ast.FunctionDef) and n.name=='__init__')
    require(digest(constructor)==digest(ast.parse(CONSTRUCTOR).body[0]),'DSU constructor changed')
    require(digest(item_init)==digest(ast.parse(ITEM).body[0]),'DSU item constructor changed')
    modules=[FORMAL/'LNF/Reducible'/name for name in ['SourceUfSweepDisjointSetSeed.lean','SourceOfflineDsuConstructor.lean']]
    raw=modules[0].read_bytes()
    require(hashes=={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},'Sources changed during binding')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'source_sha256':hashes,'modeled_call_ast_sha256':digest(expected),'constructor_ast_sha256':digest(constructor),'item_constructor_ast_sha256':digest(item_init),'unmodeled_suffix_ast_sha256':[digest(n) for n in sweeps[0].body[4:]],'reused_seed_leaf_sha256':hashlib.sha256(prior_path.read_bytes()).hexdigest(),'lean_modules_sha256':{m.name:hashlib.sha256(m.read_bytes()).hexdigest() for m in modules},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'Actual pred.keys() call and non-None native DisjointSet constructor, including item allocation and writes. Derive fresh lp and forest, lp forest reference, retained actual predecessor dictionary and backend storage, and all prior object frames, including seeded parent/type rows. BEFORE storage/registry and row reads only.','residual':'Per-key DSU forest/item value/self-parent/rank-zero invariant, chronological composition with seed prefix, sweep loop/results, caller history, whole D3 and both papers incomplete. Current call reads actual call-state keys; equality to initial seed-state keys requires prefix composition.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf'}
if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_SWEEP_DSU_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'DSU call finite product stale')
    print('Finite DSU call/constructor binding checked; per-key invariant and recursive gate remain open.')
