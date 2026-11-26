"""Reuse exact DSU call/constructor binding for the per-key initialization proof."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_uf_sweep_dsu_binding import products as call_products
from source_dfs_d3_binding import FORMAL,require

def products():
    prior=call_products();path=FORMAL/'UF_SWEEP_DSU_SOURCE_BINDING.json'
    require((json.dumps(prior,indent=2)+'\n').encode()==path.read_bytes(),'Prior DSU source binding changed')
    module=FORMAL/'LNF/Reducible/SourceUfSweepDisjointSetRows.lean';raw=module.read_bytes()
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'reused_dsu_call_leaf_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'source_sha256':prior['source_sha256'],'lean_modules_sha256':{module.name:hashlib.sha256(raw).hexdigest()},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'Actual constructor initialization loop derives exact forest content domain on the actual pred.keys() iteration list, and every stored reference item has value equal to its key, parent equal to itself, rank zero. Arbitrary finite lists and repeated keys allowed. No desired AFTER premise; actual source run only.','residual':'Chronological seed/call composition, semantic predecessor-key completeness, forest iteration order, sweep union/find/results and whole D3/caller/snapshot remain open. Both papers incomplete.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf'}
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_SWEEP_DSU_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(raw==path.read_bytes(),'DSU rows finite binding stale')
    print('Finite DSU rows binding checked; chronological composition and recursive gate remain open.')
