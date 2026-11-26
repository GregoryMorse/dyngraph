"""Actual normal UF sweep return; exception traversal does not return a tuple."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import ast,hashlib,json,re
from source_uf_sweep_outer_binding import products as outer_products
from source_dfs_d3_binding import FORMAL,REPO,digest,require
def products():
    prior=outer_products();path=FORMAL/'UF_SWEEP_OUTER_SOURCE_BINDING.json'
    require((json.dumps(prior,indent=2)+'\n').encode()==path.read_bytes(),'Prior outer binding changed')
    sources=[REPO/'lnf/lnf_inc_unionfind.py',FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py']
    hashes={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    expected=ast.parse('def modeled():\n return lp, loopParent, looptype').body[0].body[0]
    for p in sources:
        sweep=next(n for n in ast.parse(p.read_bytes()).body if isinstance(n,ast.FunctionDef) and n.name=='_full_uf_sweep')
        require(len(sweep.body)==6 and digest(sweep.body[5])==digest(expected),'Actual return changed')
    module=FORMAL/'LNF/Reducible/SourceUfSweepReturn.lean';raw=module.read_bytes()
    require(hashes=={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},'Source changed during binding')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'reused_outer_leaf_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'source_sha256':hashes,'return_ast_sha256':digest(expected),'lean_modules_sha256':{module.name:hashlib.sha256(raw).hexdigest()},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'Actual normal traversal then tuple allocation in lp/loopParent/looptype order; derive private memory, original freshness, exact tuple/native role and caller storage preservation. ValueError paths have no return tuple.','residual':'Rebuild tuple unpack and receiver field assignments/counters, chronological caller history/layout, semantic loop correctness, totality/physical, recursive source gate, whole D3/snapshot and both papers.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf'}
if __name__=='__main__':
    import argparse,resource
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_SWEEP_RETURN_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(raw==path.read_bytes(),'UF return binding stale')
    print('Finite actual UF normal-return binding checked; rebuild and recursive gate remain open.')
