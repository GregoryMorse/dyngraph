"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfFallbackLoopState', 'SourceUfFallbackLoopPointer', 'SourceUfFallbackLoopDfs', 'SourceUfFallbackLoopForest', 'SourceUfFallbackHelperLoopObservations']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_FALLBACK_FOREST_DFS_SOURCE_BINDING.json']:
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
    require(len(roots)==5,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceUfFallbackReject_restoreLoop_state derives exact original parent/type/count dictionaries and array, work/last_size and caller loop references from native saved inputs, fresh capture and actual loop. sourceUfFallbackReject_restoreLoop_treePointerFrame derives old tree pointers through actual caller, failed fallback, cleanup and restore. sourceUfFallbackReject_restoreLoop_dfsFields preserves auxiliary pred/root/enabled-level payloads, reverse/child/interval dictionaries and every original referenced row array through the loop, handling original container aliases. sourceUfFallbackReject_restoreLoop_dfsForestFields additionally preserves original forest dictionary, caller lp and original item parent/rank. sourceUfFallbackReject_restoreHelper_loopObservations binds all these observations and loop state to the actual full-helper FINAL state.','before_domain':'Fixed registered vertices; original BEFORE maintained backend/both graph registries, parent/type/caller ownership/exclusions, lp native type/private71 ownership and lp not self, forest72, payload reads/item typing. Actual capture/registration/edge/incremental DFS/fallback counter/cost/failure/conditional cleanup/helper prefix/row/interleave/reverse/forest/loop transitions; full-helper root inverts actual helper run. Forest roots require original forest key-order completeness. Native selections, saved contents and suffix frames are derived. No desired AFTER reads/frames/owners/contents, SourceOuterMemory or unchanged after-state.','native_boundary':'Actual full-helper final DFS/forest/item and loop observations; caller DFS references and reject return remain open.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreHelper_dfsReferences: propagate three caller DFS pointers assigned by actual helper prefix through actual row/interleave/reverse/forest/loop suffix; combine final helper observations and bind reject counter/return. Dispatch/catch, chronological membership flags/caller histories and all native BEFORE-domain derivations remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_FALLBACK_LOOP_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Fallback loop binding stale')
    print('Finite fallback loop binding passed; full/recursive scopes partial.')
