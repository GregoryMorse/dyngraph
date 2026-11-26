"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfRebuildNormalizedRows']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    predecessors={};modules={}
    for name in ['UF_REBUILD_CALLER_SOURCE_BINDING.json']:
        path=FORMAL/name;data=json.loads(path.read_bytes());predecessors[name]=sha(path)
        prior=data.get('lean_modules_sha256',{})
        if 'lean_module' in data:prior={data['lean_module']:data['lean_module_sha256']}
        for module,expected in prior.items():
            module=module.removesuffix('.lean');require(sha(FORMAL/'LNF/Reducible'/f'{module}.lean')==expected,'Prior module changed: '+module)
            modules[module]=expected
    for module in ['SourceUfDryCallRestoreRows', 'SourceUfDryRejectRows', 'SourceUfNormalizedRows', 'SourceUfOldRowsRestore']:
        modules[module]=sha(FORMAL/'LNF/Reducible'/f'{module}.lean')
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M)]
    require(len(roots)==4,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'Four roots normalize actual child/interval old-row restore enumerations and prove target dictionary plus every referenced row value equal to the rebuilt capture boundary, through registration, edge insertion, DFS, dry run and restore prefix, with rejection graph cleanup in the rejection pair. Row selection and key completeness are derived from actual restore and existing snapshot reads.','before_domain':'Ordinary BEFORE caller graph storage, private receiver ownership/excluded role and DFS snapshot reads; actual normal rebuild, prepared capture and explicitly stated caller phases. Named child or interval old-row restore runs immediately after restore prefix. No desired AFTER reads, saved contents, row selection/completeness, full UF payload/auxiliary-owner/separation or SourceOuterMemory premise. Fixed-vertex edge-update paper scope.','native_boundary':'Each named old-row restore follows the actual restore prefix immediately. Full sequential child/interleave/interval/reverse/forest/loop/link restore is a separate open obligation.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfRebuild_rejectCleanup_childIntervalRestore: transport interval saved dictionary/rows through actual child restore and DFS interleave, then compose interval normalization; bind reverse/forest/loop and saved links through full caller chronology. Full rejection rollback, unrestricted adopting/tree-deleting histories, DFS-produced reads, DSU semantic invariants, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_REBUILD_NORMALIZED_ROWS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Rebuild normalized rows binding stale')
    print('Finite UF rebuild normalized old-row restore binding passed; full/recursive scopes partial.')
