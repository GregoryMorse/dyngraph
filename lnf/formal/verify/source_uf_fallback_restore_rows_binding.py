"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfRestoreRuntimeTypes', 'SourceUfFallbackRestoreRows']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_FALLBACK_RESTORE_ENTRY_SOURCE_BINDING.json']:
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
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceUfOldRowsRestore_entryDictionary derives target dictionary shape from the executed clear after its array-only slice loop. sourceUfFallbackReject_restorePrefix_savedRowFrames derives exact captured child/interval reference dictionaries, snapshot dictionaries and selected saved array frames through actual caller prefix, fallback counter, failed native DFS/UF rebuild, conditional graph cleanup and helper prefix. sourceUfFallbackReject_restorePrefix_rowsDomain derives both original row domains/separation and current saved contents. sourceUfFallbackReject_restoreChild_originalRows composes the actual normalized child old-row block to restore the original child dictionary and every referenced original child row array, with no assumed target type, selected row annotations or AFTER frame.','before_domain':'Original BEFORE maintained backend/both graph registries, parent/type/caller ownership/exclusions, lp type/distinctness, forest owner, native payload reads/item typing; actual capture/registration/edge/incremental DFS/fallback counter and cost/failure/cleanup/helper prefix. Child theorem takes an actual old-row block on original targets.children; binding this receiver from the full helper actual child-field read remains residual. Native row values, row selections, completeness and target dictionary shape are derived. Runtime type theorem is general for any actual old-row restore block. Fixed registered vertices and arbitrary membership flags; no desired AFTER reads/frames/contents, SourceOuterMemory or unchanged after-state premise.','native_boundary':'Actual failed fallback, conditional cleanup and restore prefix followed by original-child old-row block; full helper literal receiver binding and interleaved suffix remain separate.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreChild_receiver: derive the original tree succ field and original child receiver at actual full-helper evaluation after row slices; transport native tree registry, target/row owners and saved inputs through the child block, then compose actual DFS interleaving/interval/reverse and forest/link/loop suffix, original UF item parent/rank and reject counter/return. Full helper dispatch/catch and chronological original membership flags/caller histories remain open. DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_FALLBACK_RESTORE_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Fallback restore rows binding stale')
    print('Finite fallback restore rows binding passed; full/recursive scopes partial.')
