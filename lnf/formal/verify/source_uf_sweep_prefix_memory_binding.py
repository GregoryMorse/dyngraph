"""Original-state private closure for the exact chronological UF prefix."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_uf_sweep_prefix_binding import products as prefix_products
from source_dfs_d3_binding import FORMAL,require

def products():
    prior=prefix_products();path=FORMAL/'UF_SWEEP_PREFIX_SOURCE_BINDING.json'
    require((json.dumps(prior,indent=2)+'\n').encode()==path.read_bytes(),'Prior chronological prefix binding changed')
    module=FORMAL/'LNF/Reducible/SourceUfSweepSeedDsuPrivateMemory.lean';raw=module.read_bytes()
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'reused_prefix_leaf_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'source_sha256':prior['source_sha256'],'lean_modules_sha256':{module.name:hashlib.sha256(raw).hexdigest()},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'Actual chronological seed/DSU prefix derives SourceOfflinePrivateMemory relative to its original state and origin-fresh parents/types/lp/forest addresses. Ordinary BEFORE StorageLive and actual run only. All original objects/owners preserved, all new attribute/dictionary references point to original-state fresh addresses. General native allocation/write induction; no AFTER certificate.','residual':'Actual UF header and outer parent/type writes, full sweep/results, chronological caller correctness, recursive prefix gate and whole D3 remain open; both papers incomplete.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf'}
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_SWEEP_PREFIX_MEMORY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(raw==path.read_bytes(),'UF prefix memory binding stale')
    print('Finite UF prefix private-memory binding checked; actual sweep and recursive gate remain open.')
