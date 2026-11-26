"""Finite actual UF sweep forest/value and prepared link capture composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfSweepForestFrame','SourceUfSweepForestItems','SourceUfRebuildCaptureLinks']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_REBUILD_CAPTURE_PAYLOAD_SOURCE_BINDING.json']:
        path=FORMAL/name;data=json.loads(path.read_bytes());predecessors[name]=sha(path)
        prior=data.get('lean_modules_sha256',{})
        if 'lean_module' in data:prior={data['lean_module']:data['lean_module_sha256']}
        for module,expected in prior.items():
            module=module.removesuffix('.lean');require(sha(FORMAL/'LNF/Reducible'/f'{module}.lean')==expected,'Prior module changed: '+module)
            modules[module]=expected
    for module in ['SourceUfNamedFields','SourceUfSweepSeedDsuPrefix','SourceUfSweepDisjointSetRows','SourceUfInsertionLinks']:
        modules[module]=sha(FORMAL/'LNF/Reducible'/f'{module}.lean')
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M)]
    require(len(roots)==9,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'Actual header/outer frames preserve non-parent/type dictionaries and existing item value fields. Actual constructor allocations derive forest/table disjointness; traversal/return derive forest references with typed attribute items. Receiver assignments and Counter suffix preserve value reads. Actual prepared capture binds saved link parent/rank reads, rows/list, forest refs and key enumeration alongside all non-link payload contents.','before_domain':'Header/outer frame roots require actual run only; forest specialization uses BEFORE dictionary/value reads and table separation. Whole traversal/return derives these from actual seed allocations and ordinary BEFORE storage/registry. Full capture uses BEFORE caller graph storage, private receiver ownership and DFS snapshot reads with SAME actual sweep/suffix/capture. No desired intermediate/AFTER shapes/frames/contents/reads, full UF capture-boundary payload or SourceOuterMemory premise.','native_boundary':'Native logical dictionary/set/attribute/allocation/Counter/capture semantics. Actual DSU parent/rank changes remain allowed; item value preservation supplies attribute-object typing. Link enumeration equals actual forest order, but order completeness for all populated keys, restoration through whole caller, physical/library realization and semantic correctness remain separate.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'Derive forest order completeness from actual DSU constructor dictionary insertion, transport through sweep, then compose saved links with general restoration/caller. Full legal histories, DFS-produced read existence, D1/D2 repair/caller, dictionary integer/domain and DSU semantic invariants, library/physical/cost/totality and both papers remain open.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_REBUILD_CAPTURE_LINKS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Rebuild capture links binding stale')
    print('Finite UF forest/value and prepared link capture binding passed; full/recursive scopes partial.')
