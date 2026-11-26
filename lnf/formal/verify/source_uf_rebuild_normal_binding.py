"""Actual complete normal UF rebuild composition, under existing native semantics."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import ast,hashlib,json,re
from source_uf_rebuild_counters_binding import products as counter_products
from source_dfs_d3_binding import FORMAL,REPO,digest,require
BODY='''def _rebuild(self):
    self.dfs_tree, self.dfs_int, self.dfs_revint = dfs.do_dfs([self.root], self.succ)
    self.lp, self.loopParent, self.looptype = _full_uf_sweep(self.pred, self.dfs_tree, self.dfs_int, self.dfs_revint)
    from collections import Counter
    c = Counter(self.looptype.values())
    self.loopcounts = [c.get(SELF, 0), c.get(REDUCIBLE, 0), c.get(IRREDUCIBLE, 0)]
    self.work = 0
    self.last_size = max(1, len(self.succ) + sum(len(s) for s in self.succ.values()))
    self.rebuilds += 1
'''
def products():
    path=FORMAL/'UF_REBUILD_COUNTERS_SOURCE_BINDING.json'
    require((json.dumps(counter_products(),indent=2)+'\n').encode()==path.read_bytes(),'Prior counter suffix changed')
    sources=[REPO/'lnf/lnf_inc_unionfind.py',FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py']
    hashes={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    expected=ast.parse(BODY).body[0]
    for p in sources:
        cls=next(n for n in ast.parse(p.read_bytes()).body if isinstance(n,ast.ClassDef) and n.name=='UFHybridLNF')
        method=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='_rebuild')
        require(digest(method)==digest(expected),'Actual complete normal rebuild changed')
    module=FORMAL/'LNF/Reducible/SourceUfRebuildNormal.lean';raw=module.read_bytes()
    require(hashes=={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},'Sources changed during binding')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'reused_counter_leaf_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'source_sha256':hashes,'whole_rebuild_ast_sha256':digest(expected),'lean_modules_sha256':{module.name:hashlib.sha256(raw).hexdigest()},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'SAME actual chronological DFS/sweep/suffix normal run; derive caller storage/private ownership and all six DFS/loop reference fields, using native type/role and nonwritten field frames.','native_contract_boundary':'Reuses existing native Counter frequency/get0, dictionary order/type and collection models. Library/import resolution/physical implementation and legal-history realization remain separate; AST binding alone does not prove them.','residual':'Initializer and legal fixed-vertex callers/history/current semantic layout, other rejection paths, semantic DFS/LNF correctness, native library realization, totality/physical/cost, recursive source gate, whole D3/snapshot and both papers.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf'}
if __name__=='__main__':
    import argparse,resource
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_REBUILD_NORMAL_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(raw==path.read_bytes(),'Normal rebuild binding stale')
    print('Finite complete normal UF rebuild composition bound; semantic/library/recursive and whole-scope gates remain open.')
