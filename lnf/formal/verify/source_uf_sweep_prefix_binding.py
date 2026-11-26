"""Chronological first-four-statement UF sweep binding, reusing checked leaves."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import ast,hashlib,json,re
from source_uf_sweep_dsu_rows_binding import products as rows_products
from source_dfs_d3_binding import FORMAL,REPO,digest,require

def products():
    prior=rows_products();path=FORMAL/'UF_SWEEP_DSU_ROWS_SOURCE_BINDING.json'
    require((json.dumps(prior,indent=2)+'\n').encode()==path.read_bytes(),'Prior DSU rows binding changed')
    sources=[REPO/'lnf/lnf_inc_unionfind.py',FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py']
    before={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    sweeps=[next(n for n in ast.parse(p.read_bytes()).body if isinstance(n,ast.FunctionDef) and n.name=='_full_uf_sweep') for p in sources]
    modeled=[[digest(n) for n in s.body[:4]] for s in sweeps]
    require(modeled[0]==modeled[1],'Original/prepared sweep prefix mismatch')
    require(before=={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},'Sweep source changed during binding')
    module=FORMAL/'LNF/Reducible/SourceUfSweepSeedDsuPrefix.lean';raw=module.read_bytes()
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'reused_dsu_rows_leaf_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'source_sha256':prior['source_sha256'],'modeled_prefix_ast_sha256':modeled[0],'unmodeled_suffix_ast_sha256':[digest(n) for n in sweeps[0].body[4:]],'lean_modules_sha256':{module.name:hashlib.sha256(raw).hexdigest()},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'Chronological first four actual sweep statements. Derive predecessor dictionary identity through two comprehensions and zero writes; compose actual DSU call using SAME original predecessor keys; retain backend storage, graph registry, parent/type initial contents and DSU initial domain/item fields. BEFORE storage/registry and actual run only.','residual':'Whole sweep and caller semantic correctness, semantic key completeness, physical iteration, private-origin closure for UF parent/type writes, recursive prefix gate and both papers remain open.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf'}
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_SWEEP_PREFIX_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(raw==path.read_bytes(),'UF prefix finite binding stale')
    print('Finite chronological UF seed/DSU prefix binding checked; sweep and recursive gate remain open.')
