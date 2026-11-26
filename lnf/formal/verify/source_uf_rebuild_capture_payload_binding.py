"""Finite actual UF rebuild native payload and prepared capture composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfRebuildPayloadShapes','SourceUfRebuildCapturePayload']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_SWEEP_DICTIONARIES_SOURCE_BINDING.json','UF_REBUILD_SNAPSHOT_SOURCE_BINDING.json']:
        path=FORMAL/name;data=json.loads(path.read_bytes());predecessors[name]=sha(path)
        prior=data.get('lean_modules_sha256',{})
        if 'lean_module' in data:prior={data['lean_module']:data['lean_module_sha256']}
        for module,expected in prior.items():
            module=module.removesuffix('.lean');require(sha(FORMAL/'LNF/Reducible'/f'{module}.lean')==expected,'Prior module changed: '+module)
            modules[module]=expected
    for module in ['SourceUfRowEntryFrames','SourceUfLinkRestore','SourceUfRebuildCounters','SourceUfRebuildSweepResult','SourceUfInsertionValues']:
        modules[module]=sha(FORMAL/'LNF/Reducible'/f'{module}.lean')
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M)]
    require(len(roots)==5,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'Actual normal sweep receiver assignments preserve produced parent/type/forest dictionary shapes. Counter suffix preserves all preexisting dictionaries and produces an integer triple counts array. SAME chronological sweep/suffix derives full native non-link UF payload reads and actual prepared capture contents, with SAME pre-sweep DFS payload.','before_domain':'Shape roots use BEFORE storage/registry or ordinary dictionary typing and actual transitions; counts shape uses actual suffix only. Full payload roots use BEFORE caller graph storage, private receiver ownership and DFS snapshot reads, plus actual chronological sweep/suffix/capture at the same targets. No full UF capture-boundary reads, intermediate or AFTER typing/contents/frames/ownership or SourceOuterMemory premise.','native_boundary':'Existing native Counter/dictionary/get/list/receiver-attribute semantics; actual capture and library transitions. UF dictionary values are whatever the run produced. Link rows, forest item/reference validity, semantic correctness, physical realization and totality remain separate.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'Derive actual sweep forest entries/reference-item typing through mutable DSU operations and compose captured links/full restore caller. Full legal histories, DFS-produced read existence, D1/D2 repair/caller, dictionary integer-value/domain and DSU semantic invariants, library/physical/cost/totality and both papers remain open.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_REBUILD_CAPTURE_PAYLOAD_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Rebuild capture payload binding stale')
    print('Finite UF rebuild non-link payload and capture binding passed; full/recursive scopes partial.')
