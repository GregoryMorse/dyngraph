"""Finite actual UF sweep dictionary typing and seed/return composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfSweepDictionaries','SourceUfSweepReturnDictionaries']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_REBUILD_NORMAL_SOURCE_BINDING.json','UF_INSERTION_VALUES_SOURCE_BINDING.json']:
        path=FORMAL/name;data=json.loads(path.read_bytes());predecessors[name]=sha(path)
        prior=data.get('lean_modules_sha256',{})
        if 'lean_module' in data:prior={data['lean_module']:data['lean_module_sha256']}
        for module,expected in prior.items():
            module=module.removesuffix('.lean');require(sha(FORMAL/'LNF/Reducible'/f'{module}.lean')==expected,'Prior module changed: '+module)
            modules[module]=expected
    for module in ['SourceUfRowEntryFrames','SourceUfSweepHeader','SourceUfSweepOuter','SourceUfSweepSeedDsuPrefix','SourceUfSweepReturn']:
        modules[module]=sha(FORMAL/'LNF/Reducible'/f'{module}.lean')
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M)]
    require(len(roots)==5,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'Actual header and outer sweep preserve native dictionary typing through either verdict. Actual seed constructor, chronological traversal and return allocation derive parent/type/forest dictionary shapes and exact three-reference return tuple.','before_domain':'Header/outer: ordinary BEFORE dictionary typing and actual run, with no freshness or alias-separation premise. Traversal/return: ordinary BEFORE MaintainedBackendStorage and predecessor GraphCellRegistry, actual seed/traversal/return. No intermediate or AFTER typing, contents, frame, reads, ownership or SourceOuterMemory premise.','native_boundary':'Existing native dictionary/set/attribute/allocation transitions, both outer verdicts, actual DSU find and ordered union frames. Dictionary contents can change; type preservation is not integer-value, domain, DSU correctness, physical realization or totality.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'Bind normal receiver writes and counts array typing; construct actual endpoint full UF payload reads and compose capture/restore. Dictionary integer-value/domain and DSU invariants, DFS-produced read existence, unrestricted histories, D1/D2 repair/caller, physical/cost/totality and both papers remain open.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_SWEEP_DICTIONARIES_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Sweep dictionary binding stale')
    print('Finite actual UF sweep dictionary typing binding passed; full/recursive scopes partial.')
