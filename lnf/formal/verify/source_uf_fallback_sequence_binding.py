"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfFallbackRestoreSequence', 'SourceUfFallbackHelperSequence', 'SourceUfFallbackSequenceMemory']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_FALLBACK_INTERVAL_ROWS_SOURCE_BINDING.json']:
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
    require(len(roots)==4,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceUfFallbackReject_restoreRows_sequence derives exact original reverse dictionary restoration and preservation of both original child/interval dictionaries and every referenced original array through native reverse restore. sourceUfFallbackReject_restoreHelper_sequence binds these restored observations to the actual full-helper tuple decoding and original receiver. sourceUfFallbackReject_restoreRows_entryMemory derives original tree registry, saved memory, all captured owners and private-storage frame at the reverse endpoint. sourceUfFallbackReject_restoreDfs_forestInputs composes that native frame with prior saved inputs to derive forest values, links list, every link row, outer tuple and outer saved-memory domain for the forest/link suffix.','before_domain':'Fixed registered vertices; original BEFORE maintained backend/both graph registries, parent/type/caller ownership and exclusions, lp native type/private71 ownership, forest72, native payload reads/item typing; actual capture/registration/edge/incremental DFS/fallback counter/cost/failure/conditional cleanup/helper prefix, row/interleave and reverse blocks. No desired AFTER reads, frames, owners or contents; no SourceOuterMemory or unchanged after-state. Native selections and runtime dictionary type are derived. Endpoint follows reverse restoration and precedes forest/link/loop suffix.','native_boundary':'Actual failed fallback helper reverse endpoint; forest/link/loop suffix open.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreDfs_forestReceiver: derive original lp receiver at actual forest entry, compose native forest/link restoration and loop suffix, preserving original DFS observations and UF item parent/rank, then reject counter/return. Full helper final observations, dispatch/catch, chronological membership flags/caller histories, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers remain open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_FALLBACK_SEQUENCE_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Fallback sequence binding stale')
    print('Finite fallback sequence binding passed; full/recursive scopes partial.')
