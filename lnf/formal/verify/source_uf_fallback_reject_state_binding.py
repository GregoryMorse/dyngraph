"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfFallbackHelperReferences', 'SourceUfFallbackHelperObservations', 'SourceUfFallbackReturnObservations', 'SourceUfFallbackCounterFrame', 'SourceUfFallbackRejectCounter']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_FALLBACK_LOOP_SOURCE_BINDING.json']:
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
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceUfFallbackReject_restoreHelper_dfsReferences derives all three original caller DFS references through native prefix assignments and actual restore suffix. sourceUfFallbackReject_restoreHelper_observations combines them with all original DFS/forest/item parent-rank and loop state observations at actual helper FINAL state. sourceUfFallbackReject_return_backendObservations preserves these through actual reject tail and binds its logical completion and actual counter increment. sourceUfRebuild_callerNamedFieldFrame and sourceUfFallbackFailure_callerNamedFieldFrame derive caller named-field conservation excluding only three DFS assignments. sourceUfFallbackReject_counterAndCompletion binds rejected_ops increment to its probed-state value through actual fallback increment/failure, cleanup, helper and reject tail.','before_domain':'Fixed registered-vertex scope. Helper/backend roots retain original BEFORE maintained backend/both graph registries, parent/type/caller ownership/exclusions, lp native type/private71 ownership and lp not self, forest72, payload reads/item typing; actual caller/fallback/cleanup/helper transitions. Combined backend roots retain original forest key-order completeness. Counter segment starts at actual probed state with native live/graph/caller ownership and rejected_ops read, then actual increment/failure/cleanup/helper/tail; it does not derive this read from original pre-call history. Native selections, saved contents and suffix frames derived; no desired AFTER reads/frames/owners/contents, SourceOuterMemory or unchanged-state premise.','native_boundary':'Actual reject-tail backend observations and counter/return from probed state; paired graph rollback and original pre-call counter binding open.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_pairedGraphRollback: derive old graph dictionary/cell contents through actual failed fallback using fresh rebuild/sweep memory, then compose actual chronological membership flags, conditional cleanup, helper and reject tail. Original pre-call rejected_ops binding through fixed-vertex preamble, outer dispatch/catch, chronological caller histories and native BEFORE-domain derivations remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_FALLBACK_REJECT_STATE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Fallback reject-state binding stale')
    print('Finite fallback reject-state binding passed; full/recursive scopes partial.')
