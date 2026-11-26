"""Actual second UF rebuild statement, including complete normal sweep and writes."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import ast,hashlib,json,re
from source_uf_sweep_return_binding import products as return_products
from source_uf_sweep_inputs_binding import products as input_products
from source_dfs_d3_binding import FORMAL,REPO,digest,require
def products():
    reused={}
    for make,name in [(return_products,'UF_SWEEP_RETURN_SOURCE_BINDING.json'),(input_products,'UF_SWEEP_INPUTS_SOURCE_BINDING.json')]:
        path=FORMAL/name
        require((json.dumps(make(),indent=2)+'\n').encode()==path.read_bytes(),'Prior finite binding changed: '+name)
        reused[name]=hashlib.sha256(path.read_bytes()).hexdigest()
    sources=[REPO/'lnf/lnf_inc_unionfind.py',FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py']
    hashes={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    expected=ast.parse('self.lp, self.loopParent, self.looptype = _full_uf_sweep(self.pred, self.dfs_tree, self.dfs_int, self.dfs_revint)').body[0]
    suffix=[]
    for p in sources:
        cls=next(n for n in ast.parse(p.read_bytes()).body if isinstance(n,ast.ClassDef) and n.name=='UFHybridLNF')
        method=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='_rebuild')
        require(digest(method.body[1])==digest(expected),'Actual second rebuild statement changed')
        suffix.append([digest(n) for n in method.body[2:]])
    require(suffix[0]==suffix[1],'Original/prepared rebuild suffix differs')
    module=FORMAL/'LNF/Reducible/SourceUfRebuildSweepResult.lean';raw=module.read_bytes()
    require(hashes=={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},'Sources changed during binding')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'reused_finite_leaves_sha256':reused,'source_sha256':hashes,'rebuild_sweep_statement_ast_sha256':digest(expected),'unmodeled_suffix_ast_sha256':suffix[0],'lean_modules_sha256':{module.name:hashlib.sha256(raw).hexdigest()},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'Actual argument evaluation, SAME complete normal sweep/return, native tuple unpack, three receiver attribute writes; exact result fields, caller storage/private owner preservation; immediate actual DFS/sweep chronological composition.','residual':'Counter/loopcounts/work/last_size/rebuilds suffix, chronological caller histories/layout, semantic loop correctness, totality/physical, recursive source gate, whole D3/snapshot and both papers.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf'}
if __name__=='__main__':
    import argparse,resource
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_REBUILD_SWEEP_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(raw==path.read_bytes(),'Rebuild sweep binding stale')
    print('Finite actual rebuild sweep/return/unpack/assignments binding checked; suffix and recursive gate remain open.')
