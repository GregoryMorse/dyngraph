"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfFallbackRestoreEntry']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_FALLBACK_REJECT_INPUTS_SOURCE_BINDING.json']:
        path=FORMAL/name;data=json.loads(path.read_bytes());predecessors[name]=sha(path)
        prior=data.get('lean_modules_sha256',{})
        if 'lean_module' in data:prior={data['lean_module']:data['lean_module_sha256']}
        for module,expected in prior.items():
            module=module.removesuffix('.lean');require(sha(FORMAL/'LNF/Reducible'/f'{module}.lean')==expected,'Prior module changed: '+module)
            modules[module]=expected
    for module in ['SourceUfFallbackRejectInputs','SourceUfNormalizedRows','SourceUfOldRowsRestore','SourceUfDryCallRestorePrefix','SourceUfInsertionValues']:
        modules[module]=sha(FORMAL/'LNF/Reducible'/f'{module}.lean')
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M)]
    require(len(roots)==4,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceUfSavedChildRows_nativeDomain and sourceUfSavedIntervalRows_nativeDomain derive normalized source-selected row domains and actual saved array contents from native payload contents and actual old-row restore runs. sourceUfFallbackReject_restorePrefix_savedInputs derives all seven saved-input clauses and the original three DFS references after the actual helper prefix, following capture/registration/edge/incremental DFS/counter/cost/failed rebuild/cleanup. sourceUfFallbackReject_restoreChild_nativeDomain composes the child-row result with that full caller prefix; row proof annotations are not assumed correct.','before_domain':'Native block lemmas take only BEFORE UfInsertionPayloadContents and an actual old-row restore run. Caller lemmas retain original BEFORE maintained backend/both graph registries, parent/type/caller ownership/exclusions, lp type/distinctness, forest owner, native payload reads/item typing, actual capture/registration/edge/DFS/counter/cost/failure/cleanup and helper prefix. Caller child lemma supplies an actual source old-row run; normalized rows have identical keys/row/source receivers and identical native states. No desired AFTER saved contents, row-value annotation, SourceOuterMemory or unchanged-state premise. Fixed registered vertices, arbitrary membership flags not yet chronologically bound; original target child receiver identification remains residual.','native_boundary':'Prepared failed fallback and cleanup followed by actual restore prefix and source-selected child old-row block; interval native block domain is generic, not a proof of full interleaving.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreChild_originalRows: derive original child receiver/type and capture-relative saved dictionary/array frames through failed fallback, then compose existing old-row restore theorem with the now-derived normalized native domain. Carry interval interleaving/reverse and forest/link/loop suffix, original UF item parent/rank and reject return/counter to sourceUfFallbackReject_restoreHelper_observations. Dispatch/catch selection, original membership flags and whole caller histories remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_FALLBACK_RESTORE_ENTRY_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Fallback restore entry binding stale')
    print('Finite fallback restore entry binding passed; full/recursive scopes partial.')
