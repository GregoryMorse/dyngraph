"""Finite actual rebuild suffix binding; native Counter contract, not physical implementation."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import ast,hashlib,json,re
from source_uf_rebuild_sweep_binding import products as sweep_products
from source_dfs_d3_binding import FORMAL,REPO,digest,require
SUFFIX='''def modeled(self):
    from collections import Counter
    c = Counter(self.looptype.values())
    self.loopcounts = [c.get(SELF, 0), c.get(REDUCIBLE, 0), c.get(IRREDUCIBLE, 0)]
    self.work = 0
    self.last_size = max(1, len(self.succ) + sum(len(s) for s in self.succ.values()))
    self.rebuilds += 1
'''
def products():
    path=FORMAL/'UF_REBUILD_SWEEP_SOURCE_BINDING.json'
    require((json.dumps(sweep_products(),indent=2)+'\n').encode()==path.read_bytes(),'Prior sweep binding changed')
    sources=[REPO/'lnf/lnf_inc_unionfind.py',FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py',REPO/'lnf/lnf_common.py']
    hashes={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    expected=[digest(n) for n in ast.parse(SUFFIX).body[0].body]
    for p in sources[:2]:
        cls=next(n for n in ast.parse(p.read_bytes()).body if isinstance(n,ast.ClassDef) and n.name=='UFHybridLNF')
        method=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='_rebuild')
        require([digest(n) for n in method.body[2:]]==expected,'Actual counter suffix changed')
    constants=ast.parse('NONHEADER, REDUCIBLE, IRREDUCIBLE, SELF = 0, 1, 2, 3').body[0]
    require(any(digest(n)==digest(constants) for n in ast.parse(sources[2].read_bytes()).body),'Constants changed')
    module=FORMAL/'LNF/Reducible/SourceUfRebuildCounters.lean';raw=module.read_bytes()
    require(hashes=={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},'Source changed during binding')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_leaf_checked_recursive_prefix_pending','whole_scope_closed':False,'correction_applied':False,'reused_sweep_leaf_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'source_sha256':hashes,'suffix_statements_ast_sha256':expected,'lean_modules_sha256':{module.name:hashlib.sha256(raw).hexdigest()},'proof_roots':['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',raw.decode(),re.M)],'scope':'Native integer Counter value-frequency dictionary allocation, three get/default reads/list allocation, work reset, native succ key/set lengths sum/max and rebuild counter read/increment/write; derive caller storage and nonwritten receiver field frames.','native_contract_boundary':'Counter is modeled at integer value-frequency/dictionary semantics, not proved from collections implementation/import resolution. Dictionary key-order/type/uniqueness invariants belong to legal native histories. Physical/library implementation, allocation/ABI and iteration representation remain separate gaps; no interpreter layer or promotion.','residual':'Compose actual full normal rebuild and initializer/callers, native library contract/source realization, chronological histories/layout, semantic loop correctness, totality/physical, recursive gate, whole D3/snapshot and both papers.','recursive_prefix_validation':'pending_preserved_256MiB_failure_not_discharged_by_this_leaf'}
if __name__=='__main__':
    import argparse,resource
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_REBUILD_COUNTERS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(raw==path.read_bytes(),'Rebuild counters binding stale')
    print('Finite actual counter suffix bound at native semantics; library realization/recursive gate/whole claim remain open.')
