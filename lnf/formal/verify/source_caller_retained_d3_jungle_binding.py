"""Finite composition binding; recursive ancestor gate explicitly remains pending."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from pathlib import Path
from source_dfs_d3_binding import FORMAL,REPO,FROZEN,require
MODULES=['SourceCallerRetainedD3JungleGuards','SourceCallerSeededRetainedD3Jungle']
PREDECESSORS=['CALLER_D3_CURRENT_OUTER_SOURCE_BINDING.json','CONSTRUCTED_D3_JUNGLE_SOURCE_BINDING.json','CALLER_REGISTRATION_JUNGLE_SOURCE_BINDING.json']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'dfs.py':FROZEN['dfs.py'],'lnf/lnf_verify.py':'1bf2a30c04db4af315e9c05901ccf92c7c2f2f7c29ddaebc96556cdc3cd3a094'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen literal sources changed')
    predecessors={};modules={}
    for name in PREDECESSORS:
        path=FORMAL/name;raw=path.read_bytes();data=json.loads(raw)
        predecessors[name]=hashlib.sha256(raw).hexdigest()
        for module,expected in data['lean_modules_sha256'].items():
            path=FORMAL/'LNF/Reducible'/f'{module}.lean'
            require(sha(path)==expected,'Prior bound Lean module changed: '+module)
        modules.update(data['lean_modules_sha256'])
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots.extend('LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M))
    require(len(roots)==2,'Wrong public roots')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Source changed during check')
    return {'schema_version':1,'claim_id':'red:inline:dfs_d3','shared_dependency':'red:inline:snapshot_binding','proof_roots':roots,'source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'scope':'General represented BEFORE Jungle/clock and actual retained D3 history yields both literal guard outcomes at relocated row addresses; actual constructor/registration/seed specialization derives all initial reads and Jungle correspondence. Same endpoint graph membership and actual caller tuple/environment.','history_domain':'Fixed registered vertices; rejected absent-pair insertion with retained incidence, accepted non-adopting insertion, non-tree deletion with surviving incidence; native source run semantics. Arbitrary adopting/tree-deleting histories excluded from this finite clause.','semantic_limit':'Constructed registration star is structural Jungle, not a Configuration DFS-validity claim for arbitrary seed edges. Native logical execution and bindings do not prove physical/library realization or caller verdict correctness.','whole_scope_closed':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite predecessor file/module checks do not run or discharge ancestor recursion','correction_applied':False,'residual':'D3 complete legal-history/domain review; adopting and tree-deleting histories, D1/D2, repair/caller correctness, native/physical/cost/totality, UF prepared correction and both papers remain open.'}
if __name__=='__main__':
    import argparse,resource
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'CALLER_RETAINED_D3_JUNGLE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Composition binding stale')
    print('Finite retained D3 Jungle/guard composition binding passed; recursive/full scopes remain open.')
