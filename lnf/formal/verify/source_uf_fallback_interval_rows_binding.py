"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfFallbackRetainedOwners', 'SourceUfFallbackChildEntry', 'SourceUfFallbackIntervalRows', 'SourceUfFallbackHelperRows']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_FALLBACK_CHILD_RECEIVER_SOURCE_BINDING.json']:
        path=FORMAL/name;data=json.loads(path.read_bytes());predecessors[name]=sha(path)
        prior=data.get('lean_modules_sha256',{})
        if 'lean_module' in data:prior={data['lean_module']:data['lean_module_sha256']}
        for module,expected in prior.items():
            module=module.removesuffix('.lean');require(sha(FORMAL/'LNF/Reducible'/f'{module}.lean')==expected,'Prior module changed: '+module)
            modules[module]=expected
    for module in ['SourceUfFallbackRestoreEntry','SourceUfFallbackSavedDictionaries','SourceUfFallbackSavedArrays','SourceUfDryRejectRows','SourceUfCapturedRowsDomain','SourceUfOldRowsRestore','SourceUfDryCallRestoreRows','SourceUfRegistrationDfsProbe','SourceUfCallerFallbackInputs','SourceUfRebuildDfsStorage','SourceDfsHeapMutation','SourceDfsJointRestore']:
        modules[module]=sha(FORMAL/'LNF/Reducible'/f'{module}.lean')
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M)]
    require(len(roots)==7,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceWholeRebuild_oldOwners, sourceUfRebuild_dfsOldOwners and sourceUfFallbackFailure_oldOwners derive every original owner through the actual native rebuild and interrupted UF sweep. sourceUfFallbackReject_restorePrefix_entryMemory derives the original tree field registry and every captured owner at helper prefix. sourceUfFallbackReject_restoreChild_entryMemory derives tree registry, saved memory, captured owners, private storage frame and protected interval reference/row arrays after the actual child block, normalizing native row values internally. sourceUfFallbackReject_restoreInterval_originalRows composes child restore, actual pred/root/level interleaving and interval restore: both original dictionaries and all their referenced original row arrays are restored at the interval-block endpoint; interval selections, key completeness and runtime type are derived. sourceUfFallbackReject_restoreHelper_twoRows binds these segments and exact restored observations to tuple decoding and receiver evaluation in the actual full helper.','before_domain':'Fixed registered vertices; original BEFORE maintained backend/both graph registries, parent/type/caller ownership and exclusions, lp native type/private71 ownership, forest72, native payload reads/item typing; actual capture/registration/edge/incremental DFS/fallback counter/cost/failure/conditional cleanup/helper prefix and native row/interleave blocks. No desired AFTER reads, frames, owners or contents; no SourceOuterMemory or unchanged after-state premise. Actual normalized selections are derived. Full helper tuple/receiver binding reuses prior child receiver proof; later reverse/forest/link/loop suffix remains open.','native_boundary':'Actual failed fallback through interleaved child/interval row block endpoint; reverse and UF suffix remain open.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreRows_sequence: carry the bound two-row segment plus tree registry/saved inputs through reverse restoration; then compose forest/link/loop suffix, original UF item parent/rank and reject counter/return. Full helper final observations, dispatch/catch, chronological original membership flags/caller histories remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_FALLBACK_INTERVAL_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Fallback interval rows binding stale')
    print('Finite fallback interval rows binding passed; full/recursive scopes partial.')
