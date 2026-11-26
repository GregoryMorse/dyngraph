"""Finite original/prepared UF rebuild first-statement binding; recursive gate stays open."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse,ast,hashlib,json,re
from source_uf_init_graph_prefix_binding import products as init_products
from source_dfs_d3_binding import FORMAL,REPO,digest,require
TEMPLATE='''def _rebuild(self):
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
    prior=init_products()
    require((json.dumps(prior,indent=2)+'\n').encode()==(FORMAL/'UF_INIT_GRAPH_PREFIX_SOURCE_BINDING.json').read_bytes(),'Prior initializer leaf changed')
    paths=[REPO/'lnf/lnf_inc_unionfind.py',FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py']
    hashes={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    template=ast.parse(TEMPLATE).body[0]
    for p in paths:
        cls=next(n for n in ast.parse(p.read_bytes()).body if isinstance(n,ast.ClassDef) and n.name=='UFHybridLNF')
        method=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='_rebuild')
        require(digest(method)==digest(template),'Actual UF rebuild statement/order changed')
    module=FORMAL/'LNF/Reducible/SourceUfRebuildDfsResult.lean';raw=module.read_bytes()
    require(hashes=={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},'Sources changed during binding')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'source_sha256':hashes,'rebuild_ast_sha256':digest(template),'modeled_first_statement_ast_sha256':digest(template.body[0]),'unmodeled_suffix_ast_sha256':[digest(n) for n in template.body[1:]],'reused_initializer_leaf_sha256':hashlib.sha256((FORMAL/'UF_INIT_GRAPH_PREFIX_SOURCE_BINDING.json').read_bytes()).hexdigest(),'lean_modules_sha256':{module.name:hashlib.sha256(raw).hexdigest()},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'Native integer self.root, [root] allocation before self.succ evaluation, existing actual DFS setup/seed/while/return tuple witness, native arity-three unpack and left-to-right dfs_tree/dfs_int/dfs_revint writes. Normal finite first statement only; no totality claim.','finite_dependency':'Bind actual returned DFS values and preserve root/graph input fields for UF rebuild constructor/history path.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf','residual':'Actual UF sweep/counter suffix, complete initializer/legal fixed-vertex history, scratch/DSU layout, whole D3 and both papers remain open.'}
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_REBUILD_DFS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Rebuild DFS finite product stale')
    print('Finite UF rebuild first statement bound; suffix/history and recursive gates remain open.')
if __name__=='__main__':main()
