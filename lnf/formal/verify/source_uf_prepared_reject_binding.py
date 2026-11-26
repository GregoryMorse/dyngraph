"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfRebuildCallerFrames','SourceUfPreparedReject']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_REBUILD_WHOLE_HELPER_SOURCE_BINDING.json']:
        path=FORMAL/name;data=json.loads(path.read_bytes());predecessors[name]=sha(path)
        prior=data.get('lean_modules_sha256',{})
        if 'lean_module' in data:prior={data['lean_module']:data['lean_module_sha256']}
        for module,expected in prior.items():
            module=module.removesuffix('.lean');require(sha(FORMAL/'LNF/Reducible'/f'{module}.lean')==expected,'Prior module changed: '+module)
            modules[module]=expected
    for module in ['SourceUfRejectBoundObservations','SourceUfRejectOriginalObservations','SourceUfRejectGuardBinding','SourceUfEscapeReject','SourceUfRejectReturn']:
        modules[module]=sha(FORMAL/'LNF/Reducible'/f'{module}.lean')
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M)]
    require(len(roots)==3,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceUfPreparedRejectRun_restoreObservations composes actual rebuilt UF inputs with the concrete fixed-vertex dry-ESCAPE rejection caller: snapshot-before-membership/registration, candidate graph/DFS calls, graph guard cleanup, complete helper, rejected_ops increment and false/Irreducible completion. Original graph rows and caller succ/pred/counter reads are transported through actual sweep/counter suffix by two necessary frame roots. No post-rebuild read premise or assumed UF payload/owners/row enumeration.','before_domain':'BEFORE caller graph storage, private caller owner/excluded role/token exclusions, DFS snapshot reads, fixed registered x/y native graph rows, succ/pred receiver reads and rejected_ops integer; actual normal sweep/counter suffix, insertion preamble, edge, DFS and dry-ESCAPE rejection. Derived UF payload is returned with SAME initial DFS. Snapshot rollback is at rebuilt capture boundary; native graph set equality is extensional. No SourceOuterMemory or desired AFTER premise.','native_boundary':'Concrete fixed-vertex preamble/edge/DFS/dry-ESCAPE rejection source branch with actual receivers, full restore, native counter and completion; failed fallback rebuild and top-level selection of rejection remain separate.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfFallbackFailure_savedInputs: model exact interrupted fallback rebuild/ValueError chronology and prove saved native payload protection before reusing completed rejection helper; do not infer it from a normal-return rebuild. Full legal caller histories, direct-branch selection, DSU semantic correctness, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_PREPARED_REJECT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Prepared reject binding stale')
    print('Finite prepared dry-ESCAPE rejection composition binding passed; full/recursive scopes partial.')
