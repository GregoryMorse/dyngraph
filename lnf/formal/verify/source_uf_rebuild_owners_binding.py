"""Finite actual UF constructor and normal rebuild auxiliary ownership composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfSeedOwners','SourceUfSweepOwnerFrame','SourceUfRebuildOwners']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_REBUILD_FOREST_RESTORE_SOURCE_BINDING.json']:
        path=FORMAL/name;data=json.loads(path.read_bytes());predecessors[name]=sha(path)
        prior=data.get('lean_modules_sha256',{})
        if 'lean_module' in data:prior={data['lean_module']:data['lean_module_sha256']}
        for module,expected in prior.items():
            module=module.removesuffix('.lean');require(sha(FORMAL/'LNF/Reducible'/f'{module}.lean')==expected,'Prior module changed: '+module)
            modules[module]=expected
    for module in ['SourceUfDryCallForestReceiver','SourceUfSweepParentTypeSeed','SourceOfflineDsuOperations','SourceUfRebuildCounters']:
        modules[module]=sha(FORMAL/'LNF/Reducible'/f'{module}.lean')
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M)]
    require(len(roots)==7,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceUfSweep_parentTypeSeedOwners and sourceOfflineDsuConstructor_auxiliaryOwners derive actual parent/type token0, DSU receiver token71 and forest token72 owners with storage liveness. seedDsuAuxiliaryOwners composes the actual seed. headerOwnerFrame/outerOwnerFrame preserve all existing owners through actual allocations, set/table writes, find/union and both verdicts. counterSuffixOwnerFrame and sweepCounterAuxiliaryOwners derive the same owners at the actual normal rebuild endpoint.','before_domain':'Ordinary BEFORE StorageLive and SAME actual seed/constructor/header/outer/normal sweep/counter transitions. No desired AFTER ownership, liveness, typing, reads, contents, frame or SourceOuterMemory premise. Heap values, parent/rank and tables may change; the owner frame preserves existing owners only.','native_boundary':'Native logical allocation, owned attributes, dictionary/set and DSU operations. Actual contents may change. These ownership roots do not assert full caller rollback, semantic correctness or physical realization.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfRebuild_sweepCounterLpShape: derive actual DSU receiver attribute typing through sweep and counter, and receiver separation from actual allocation freshness; compose sourceUfCaller_registrationOperations_savedForest with produced full payload, complete forest order, item typing and auxiliary owners. Whole caller interleavings, unrestricted adopting/tree-deleting histories, DFS-produced reads, DSU semantic invariants, D1/D2 repair/caller, physical/library/cost/totality and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_REBUILD_OWNERS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Rebuild owners binding stale')
    print('Finite UF constructor and rebuild auxiliary owner binding passed; full/recursive scopes partial.')
