"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfFallbackRejectInputs']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_CALLER_FALLBACK_INPUTS_SOURCE_BINDING.json']:
        path=FORMAL/name;data=json.loads(path.read_bytes());predecessors[name]=sha(path)
        prior=data.get('lean_modules_sha256',{})
        if 'lean_module' in data:prior={data['lean_module']:data['lean_module_sha256']}
        for module,expected in prior.items():
            module=module.removesuffix('.lean');require(sha(FORMAL/'LNF/Reducible'/f'{module}.lean')==expected,'Prior module changed: '+module)
            modules[module]=expected
    for module in ['SourceUfCallerFallbackInputs','SourceUfRejectCallerInputs','SourceUfRejectGraphCleanup','SourceUfFallbackSavedInputs','SourceUfFallbackFailure']:
        modules[module]=sha(FORMAL/'LNF/Reducible'/f'{module}.lean')
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M)]
    require(len(roots)==2,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceUfFallbackReject_savedInputs preserves all seven native saved helper-input clauses through actual native DFS, interrupted UF traversal and independent conditional successor/predecessor cleanup. sourceUfCaller_registrationDfsFallbackReject_savedInputs derives these clauses from original BEFORE reads through actual capture, selected registration, paired insertion, incremental DFS, literal fallback counter/cost operations, failed rebuild and cleanup.','before_domain':'Generic theorem uses BEFORE native saved memory/contents, tuple/link reads, live storage and graph registry; caller theorem derives these from original maintained backend, both graph registries, parent/type/caller ownership/exclusions, lp type/distinctness, forest owner, payload reads and forest-item typing. Both take actual failed fallback and cleanup runs. Cleanup retains arbitrary hadSucc/hadPred booleans; their original chronological membership binding is residual. Fixed registered vertex edge updates, empty newly_added deletion loop. No desired AFTER reads/ownership, SourceOuterMemory, unchanged after-state or normal-return UF sweep premise.','native_boundary':'Prepared failed fallback ValueError followed by actual fixed-vertex reject graph cleanup; helper entry inputs only. Dispatch/catch selection and full helper observations remain separate.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfFallbackReject_restoreHelper_observations: extract a native seven-input restore lemma from the existing dry-path helper proof, derive original target receiver reads and row selections after fallback cleanup, and compose full helper including original UF item parent/rank and reject return/counter. Dispatch/catch selection and original hadSucc/hadPred binding remain open; saved-input protection is not whole rollback. Whole caller histories, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_FALLBACK_REJECT_INPUTS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Fallback reject inputs binding stale')
    print('Finite fallback reject inputs binding passed; full/recursive scopes partial.')
