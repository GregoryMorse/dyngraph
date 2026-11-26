"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceRebuildOldTreeAttributes', 'SourceUfFallbackChildReceiver']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_FALLBACK_RESTORE_ROWS_SOURCE_BINDING.json']:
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
    require(len(roots)==6,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceBackendSeed_existingOwnerFrame derives exact existing object/owner preservation through the fresh tree constructor and native clock allocation. sourceWholeRebuild_existingAttributeFrame handles any existing owned attribute object through setup, seed, actual DFS traversal and result allocation. sourceUfRebuild_oldTreeAttributeFrame and sourceUfFallbackFailure_oldTreeAttributeFrame preserve the original tree attributes through caller result assignments and interrupted UF sweep. sourceUfFallbackReject_restoreChild_receiver derives the original child receiver after actual capture/registration/incremental DFS/counter/failed fallback/cleanup/helper prefix/row slices. sourceUfFallbackReject_restoreHelper_childBlock decodes the actual helper tuples, binds that receiver and derives exact original child dictionary and referenced array restoration at the actual child-block endpoint.','before_domain':'Fixed registered vertices and actual native execution. Ordinary original BEFORE maintained backend/both graph registries, parent/type/caller ownership and exclusions, lp attribute type/private71 ownership, forest72 ownership, native payload reads/item typing; actual capture/registration/edge/incremental DFS/fallback counter/cost/failure/conditional cleanup/full helper run. No desired AFTER reads, owners, frames or contents; no SourceOuterMemory or unchanged after-state premise. Child-block theorem states the actual intermediate restoration endpoint, not preservation through the later helper suffix. Generic seed/whole-rebuild roots allow arbitrary existing ownership; UF caller frames separate original treeAttributes from private caller ownership.','native_boundary':'Actual helper child-block endpoint after native failed fallback; later helper suffix remains open.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreChild_entryMemory: transport tree registry, original child/row owners and saved inputs through the actual bound child block, then compose DFS interleaving, interval/reverse and forest/link/loop suffix, original UF item parent/rank and reject counter/return. Full helper final observations, dispatch/catch, chronological original membership flags/caller histories remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_FALLBACK_CHILD_RECEIVER_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Fallback child receiver binding stale')
    print('Finite fallback child receiver binding passed; full/recursive scopes partial.')
