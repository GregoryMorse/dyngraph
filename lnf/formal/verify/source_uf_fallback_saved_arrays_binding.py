"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceRebuildSavedArrayDescent', 'SourceRebuildSavedArrayPreparation', 'SourceRebuildSavedArrayLoop', 'SourceUfFallbackSavedArrays']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_FALLBACK_SAVED_DICTIONARIES_SOURCE_BINDING.json']:
        path=FORMAL/name;data=json.loads(path.read_bytes());predecessors[name]=sha(path)
        prior=data.get('lean_modules_sha256',{})
        if 'lean_module' in data:prior={data['lean_module']:data['lean_module_sha256']}
        for module,expected in prior.items():
            module=module.removesuffix('.lean');require(sha(FORMAL/'LNF/Reducible'/f'{module}.lean')==expected,'Prior module changed: '+module)
            modules[module]=expected
    for module in ['SourceUfFallbackFailure','SourceUfFallbackSavedDictionaries','SourceRebuildPendingLoop','SourceRebuildPendingPreparation','SourceRebuildCursorProtection','SourceRebuildPrepareStack','SourceWholeRebuildPendingStack','SourceDfsPrivatePrimitives']:
        modules[module]=sha(FORMAL/'LNF/Reducible'/f'{module}.lean')
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M)]
    require(len(roots)==10,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceRebuildWhile_savedArrayFrame protects BEFORE native arrays with private token distinct from stack 2 and native cursor 11 through actual finite native DFS. Pending-stack provenance establishes actual cursor/stack receiver ownership; tree target roles come from actual maintained field reads. sourceUfRebuild_dfsSavedArrayFrame composes setup/seed/loop/return and three caller assignments; sourceUfFallbackFailure_savedArrayFrame extends exact saved array contents and ownership through the actual false UF sweep.','before_domain':'BEFORE StorageLive, successor GraphCellRegistry, native array type and private owner token unequal to 2 and 11; actual native-order (none) DFS and, for fallback, caller private ownership plus SourceUfFallbackFailureRun. Loop lemma uses BEFORE maintained storage, pending-stack invariant and actual successor field; DFS wrapper derives them from actual setup/seed. Covers saved referenced rows when earlier capture/prefix provides original array type/private owner. No AFTER reads/frames/domains, unchanged-state premise, SourceOuterMemory or normal-return sweep.','native_boundary':'Actual native DFS scan/while with pending provenance and arbitrary saved arrays, fresh setup/seed/return and three caller writes, followed by false UF sweep. Includes array rows under explicit BEFORE typing/owner; catch/cleanup and full saved-input composition remain open.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfFallbackFailure_savedInputs: instantiate dictionary/array protection with actual capture and caller-prefix saved object/row owners and reads, transport all helper input relations, then compose failed fallback catch/rejection cleanup and full restore. General saved-input transport remains open. Full caller histories/branch selection, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_FALLBACK_SAVED_ARRAYS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Fallback saved arrays binding stale')
    print('Finite fallback saved array binding passed; full/recursive scopes partial.')
