"""Literal UF sweep parent/type comprehension prefix; remaining sweep is explicit."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import ast,hashlib,json,re
from source_uf_sweep_inputs_binding import products as input_products
from source_dfs_d3_binding import FORMAL,REPO,digest,require
TEMPLATE='''def _full_uf_sweep(pred, dfs_tree, dfs_int, dfs_revint):
    loopParent, looptype = {x: 0 for x in pred}, {x: NONHEADER for x in pred}
    loopParent[0] = 0
    looptype[0] = NONHEADER
'''
def products():
    prior=input_products();prior_path=FORMAL/'UF_SWEEP_INPUTS_SOURCE_BINDING.json'
    require((json.dumps(prior,indent=2)+'\n').encode()==prior_path.read_bytes(),'Prior sweep input binding changed')
    paths=[REPO/'lnf/lnf_inc_unionfind.py',FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py',REPO/'lnf/lnf_common.py']
    hashes={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    expected=ast.parse(TEMPLATE).body[0];sweeps=[]
    for path in paths[:2]:
        sweep=next(n for n in ast.parse(path.read_bytes()).body if isinstance(n,ast.FunctionDef) and n.name=='_full_uf_sweep')
        require([digest(n) for n in sweep.body[:3]]==[digest(n) for n in expected.body],'Actual sweep seed prefix changed')
        sweeps.append(sweep)
    common=ast.parse(paths[2].read_bytes())
    constants=ast.parse('NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF = 0, 1, 2, 3').body[0]
    require(any(digest(n)==digest(constants) for n in common.body),'NONHEADER integer binding changed')
    module=FORMAL/'LNF/Reducible/SourceUfSweepParentTypeSeed.lean';raw=module.read_bytes()
    require(hashes=={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},'Sources changed during binding')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'source_sha256':hashes,'modeled_prefix_ast_sha256':[digest(n) for n in expected.body],'unmodeled_suffix_ast_sha256':[digest(n) for n in sweeps[0].body[3:]],'nonheader_constant_binding_ast_sha256':digest(constants),'reused_sweep_inputs_leaf_sha256':hashlib.sha256(prior_path.read_bytes()).hexdigest(),'lean_modules_sha256':{module.name:hashlib.sha256(raw).hexdigest()},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'Actual two constant comprehensions in source evaluation order, each reading predecessor dictionary key order, allocating empty dictionary and executing native writes; then actual parent and type zero overrides. NONHEADER native integer zero. Derive same predecessor domain, contents, maintained backend storage and predecessor registry from ordinary BEFORE storage/registry and actual seed run.','residual':'DSU constructor and sweep loop/results, chronological caller initializer/history, whole D3 and both papers incomplete. Exact iteration-order and semantic graph-key completeness require caller dictionary representation; content theorem uses actual key order with no uniqueness/completeness assumption.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf'}
if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_SWEEP_SEED_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Sweep seed finite product stale')
    print('Finite UF sweep seed prefix bound; DSU/sweep suffix and recursive gate remain open.')
