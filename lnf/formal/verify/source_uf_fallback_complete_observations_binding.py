"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfFallbackHelperGraph', 'SourceUfFallbackRestoreGraphRollback', 'SourceUfFallbackSnapshotObservations', 'SourceUfFallbackOriginalCounter']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_FALLBACK_GRAPH_ROLLBACK_SOURCE_BINDING.json']:
        path=FORMAL/name;data=json.loads(path.read_bytes());predecessors[name]=sha(path)
        prior=data.get('lean_modules_sha256',{})
        if 'lean_module' in data:prior={data['lean_module']:data['lean_module_sha256']}
        for module,expected in prior.items():
            module=module.removesuffix('.lean');require(sha(FORMAL/'LNF/Reducible'/f'{module}.lean')==expected,'Prior module changed: '+module)
            modules[module]=expected
    for module in ['SourceUfFallbackRestoreEntry','SourceUfFallbackSavedDictionaries','SourceUfFallbackSavedArrays','SourceUfDryRejectRows','SourceUfCapturedRowsDomain','SourceUfOldRowsRestore','SourceUfDryCallRestoreRows','SourceUfRegistrationDfsProbe','SourceUfCallerFallbackInputs','SourceUfRebuildDfsStorage','SourceDfsHeapMutation','SourceDfsJointRestore']:
        modules[module]=sha(FORMAL/'LNF/Reducible'/f'{module}.lean')
    # Finite direct-import binding; recursive ancestor validation remains pending.
    for module in MODULES:
        text=(FORMAL/'LNF/Reducible'/f'{module}.lean').read_text()
        for dependency in re.findall(r'^import LNF.Reducible.(\w+)',text,re.M):
            modules[dependency]=sha(FORMAL/'LNF/Reducible'/f'{dependency}.lean')
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M)]
    require(len(roots)==6,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceUfFallbackReject_restoreHelper_graphFrame protects actual cleanup graph dictionaries, graph sets and owners through the full helper. sourceUfFallbackReject_restoreHelper_graphRollback derives chronological membership flags from the actual fixed-vertex preamble and restores original graph dictionary reads and integer row memberships. sourceUfFallbackReject_restoreHelper_snapshotObservations and sourceUfFallbackReject_return_snapshotObservations compose full backend/graph snapshots through helper and reject tail. sourceUfInsertionPreamble_rejectedCounter transports the original counter through capture, registration, paired insertion and DFS; sourceUfFallbackReject_originalCounterAndCompletion derives final original-counter-plus-one and logical-error completion through actual fallback failure, cleanup, helper and reject tail.','before_domain':'Fixed registered-vertex edge updates; native original maintained-backend/graph registries, payload reads, auxiliary/loop-parent/forest ownership and typed saved rows; actual preamble, paired insertion, DFS, counter increment, failed fallback, cleanup, helper and reject return. Chronological membership flags are derived, allowing endpoint aliasing. Original-counter root requires native original rejected_ops read and non-frame token. Complete forest observations require native original forest completeness. No desired AFTER reads, owners, contents or frames, SourceOuterMemory or unchanged-state premises. Graph restoration concerns integer membership, not set enumeration order.','native_boundary':'Actual original preamble through failed fallback, full restore helper and rejection return; concrete dispatch/catch and native legal-history domain binding remain open.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_dispatchBinding: bind concrete prepared fallback branch dispatch/catch and receiver addresses to these chronological runs, then review exact whole-D3 scope. Actual legal caller histories and native BEFORE-domain derivations remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_FALLBACK_COMPLETE_OBSERVATIONS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Fallback reject-state binding stale')
    print('Finite fallback complete-observations binding passed; full/recursive scopes partial.')
