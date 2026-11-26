"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfRebuildSavedDictionaries','SourceUfFallbackSavedDictionaries']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_FALLBACK_FAILURE_SOURCE_BINDING.json']:
        path=FORMAL/name;data=json.loads(path.read_bytes());predecessors[name]=sha(path)
        prior=data.get('lean_modules_sha256',{})
        if 'lean_module' in data:prior={data['lean_module']:data['lean_module_sha256']}
        for module,expected in prior.items():
            module=module.removesuffix('.lean');require(sha(FORMAL/'LNF/Reducible'/f'{module}.lean')==expected,'Prior module changed: '+module)
            modules[module]=expected
    for module in ['SourceUfFallbackFailure','SourceDfsRebuildControl','SourceDfsRebuildIterators','SourceDfsRebuildPrimitives','SourceRebuildFirstRootPop','SourceDfsPrivateFrames','SourceDfsTreeNodeHistory','SourceDfsTreeEdgeHistory']:
        modules[module]=sha(FORMAL/'LNF/Reducible'/f'{module}.lean')
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M)]
    require(len(roots)==3,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceRebuildWhile_savedDictionaryFrame proves every BEFORE native dictionary with private ownership survives the actual rebuild loop, by induction on its real prepare/scan/descend operations. sourceUfRebuild_dfsSavedDictionaryFrame extends this through root-list allocation, setup, seed, return tuple and caller DFS assignments. sourceUfFallbackFailure_savedDictionaryFrame composes this protection with the actual interrupted sweep: original saved dictionary contents and ownership survive from BEFORE DFS through ValueError.','before_domain':'BEFORE StorageLive, successor GraphCellRegistry, native dictionary type and private owner; actual DFS rebuild and, for fallback, caller private ownership plus actual SourceUfFallbackFailureRun. Dictionary token is arbitrary. No AFTER reads/frames, unchanged-state assumption, SourceOuterMemory or normal-return sweep. Saved arrays, referenced rows and original target dictionaries with non-private roles are outside this dictionary clause.','native_boundary':'Actual DFS while/scan/prepare/descend/clock and tree methods, fresh setup/constructor/return and three self assignments, followed by actual false UF sweep. Covers saved native dictionary objects, not saved arrays or catch/rejection.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfFallbackFailure_savedInputs_arrays: use actual pending-stack/cursor provenance to protect captured arrays and saved referenced rows through DFS; combine with completed dictionary protection and failed-sweep memory, then bind catch/rejection cleanup/helper. General saved-input transport is not yet complete. Full caller histories/branch selection, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_FALLBACK_SAVED_DICTIONARIES_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Fallback saved dictionaries binding stale')
    print('Finite fallback saved dictionary binding passed; full/recursive scopes partial.')
