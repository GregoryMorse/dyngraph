"""Actual initializer plus native normal rebuild; no semantic-history promotion."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import ast,hashlib,json,re
from source_uf_rebuild_normal_binding import products as normal_products
from source_uf_init_graph_prefix_binding import TEMPLATE
from source_dfs_d3_binding import FORMAL,REPO,digest,require
def products():
    path=FORMAL/'UF_REBUILD_NORMAL_SOURCE_BINDING.json'
    require((json.dumps(normal_products(),indent=2)+'\n').encode()==path.read_bytes(),'Prior normal rebuild changed')
    sources=[REPO/'lnf/lnf_inc_unionfind.py',FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py']
    hashes={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    expected=ast.parse(TEMPLATE).body[0]
    for p in sources:
        cls=next(n for n in ast.parse(p.read_bytes()).body if isinstance(n,ast.ClassDef) and n.name=='UFHybridLNF')
        init=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='__init__')
        require(digest(init)==digest(expected),'Actual initializer/trailing call changed')
    module=FORMAL/'LNF/Reducible/SourceUfInitNormal.lean';raw=module.read_bytes()
    require(hashes=={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},'Sources changed during binding')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'reused_normal_leaf_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'source_sha256':hashes,'initializer_ast_sha256':digest(expected),'lean_modules_sha256':{module.name:hashlib.sha256(raw).hexdigest()},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'Actual initializer graph prefix followed by SAME normal rebuild; derive its actual call-boundary graph registries/pred read/private owner and final caller storage/six result refs from ordinary BEFORE liveness/private caller ownership.','native_contract_boundary':'Existing native collection/Counter/import semantics and logical owner model; physical/library realization, valid dictionary/semantic histories, method resolution and totality remain separate. No higher runtime layer added.','residual':'Exact whole-D3/current caller domain review and semantic-node/address layout from actual registered/seeded DFS rows; legal fixed-vertex histories/rejection paths, semantic correctness, native realization, totality/physical/cost, recursive source gate and both papers.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf'}
if __name__=='__main__':
    import argparse,resource
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_INIT_NORMAL_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(raw==path.read_bytes(),'Init normal binding stale')
    print('Finite actual initializer/normal rebuild composition bound; D3 semantic/history/library/recursive gaps remain.')
