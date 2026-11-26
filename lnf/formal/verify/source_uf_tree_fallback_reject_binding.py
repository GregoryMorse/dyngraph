"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import ast,hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfTreeFallbackReject']
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def products():
    sources={'lnf/lnf_inc_unionfind.py':'6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py':'9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96'}
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Frozen original/prepared source changed')
    parsed=ast.parse((REPO/'lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_text())
    insertion=next(n for n in ast.walk(parsed) if isinstance(n,ast.FunctionDef) and n.name=='insert_edge')
    fallback=next(n for n in insertion.body if isinstance(n,ast.FunctionDef) and n.name=='fallback')
    guards=[n for n in insertion.body if isinstance(n,ast.If)]
    require(ast.unparse(guards[0].test)=='x == y','Self-edge guard changed')
    require(ast.unparse(guards[1].test)=='self.dfs_tree.pred[y] == x','Tree fallback guard changed')
    require(len(guards[1].body)==1 and ast.unparse(guards[1].body[0])=='return fallback()','Tree fallback call changed')
    require(ast.unparse(fallback.body[0])=='self.fallback_ops += 1','Fallback increment changed')
    require(ast.unparse(fallback.body[1])=='cost = self.last_size','Fallback cost read changed')
    attempt=fallback.body[2]
    require(isinstance(attempt,ast.Try) and len(attempt.body)==1 and ast.unparse(attempt.body[0])=='self._rebuild()','Actual rebuild call changed')
    require(len(attempt.handlers)==1 and ast.unparse(attempt.handlers[0].type)=='ValueError','Catch type changed')
    require(len(attempt.handlers[0].body)==1 and ast.unparse(attempt.handlers[0].body[0])=='return reject()','Catch continuation changed')
    require(not attempt.orelse and not attempt.finalbody,'Unexpected catch suffix')
    branch_ast={'tree_guard':hashlib.sha256(ast.dump(guards[1],include_attributes=False).encode()).hexdigest(),'fallback':hashlib.sha256(ast.dump(fallback,include_attributes=False).encode()).hexdigest()}
    predecessors={};modules={}
    for name in ['UF_FALLBACK_COMPLETE_OBSERVATIONS_SOURCE_BINDING.json']:
        path=FORMAL/name;data=json.loads(path.read_bytes());predecessors[name]=sha(path)
        prior=data.get('lean_modules_sha256',{})
        if 'lean_module' in data:prior={data['lean_module']:data['lean_module_sha256']}
        for module,expected in prior.items():
            module=module.removesuffix('.lean');require(sha(FORMAL/'LNF/Reducible'/f'{module}.lean')==expected,'Prior module changed: '+module)
            modules[module]=expected
    for module in ['SourceUfFallbackRestoreEntry','SourceUfFallbackSavedDictionaries','SourceUfFallbackSavedArrays','SourceUfDryRejectRows','SourceUfCapturedRowsDomain','SourceUfOldRowsRestore','SourceUfDryCallRestoreRows','SourceUfRegistrationDfsProbe','SourceUfCallerFallbackInputs','SourceUfRebuildDfsStorage','SourceDfsHeapMutation','SourceDfsJointRestore']:
        modules[module]=sha(FORMAL/'LNF/Reducible'/f'{module}.lean')
    # Finite direct-import binding; recursive ancestor validation remains pending.
    for module in MODULES:
        text=(FORMAL/'LNF/Reducible'/f'{module}.lean').read_text()
        for dependency in re.findall(r'^import LNF.Reducible.(\w+)',text,re.M):
            modules[dependency]=sha(FORMAL/'LNF/Reducible'/f'{dependency}.lean')
    roots=[]
    for module in MODULES:
        path=FORMAL/'LNF/Reducible'/f'{module}.lean';modules[module]=sha(path)
        roots += ['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',path.read_text(),re.M)]
    require(len(roots)==1,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'prepared_branch_ast_sha256':branch_ast,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceUfFallbackReject_dispatchBinding binds the concrete prepared x!=y/tree-parent-equals-x fallback branch: actual caller dfs_tree and pred reads, fallback counter read/increment, last_size read, caught actual rebuild failure, recorded-flag graph cleanup, full saved.tuple restore and reject return. It composes full original graph/backend snapshot observations with original rejected_ops+1 and returnedFalse/raisedIrreducible completion.','before_domain':'Fixed registered-vertex edge updates; native original backend/both graph registries, payload reads, typed captured items, caller/auxiliary/loop-parent/forest ownership, original forest completeness, rejected_ops read and non-frame token; actual preamble, paired insertion, incremental DFS and SourceUfTreeFallbackRejectRun. Its chronological guard reads are execution premises, not desired output premises. Graph observation equality is integer membership, not enumeration order; snapshot observations are the explicit UfRollbackSnapshotObservations projection, not arbitrary physical heap equality. No desired AFTER reads/owners/contents/frames or SourceOuterMemory.','native_boundary':'Concrete guarded tree-edge fallback caught-rebuild rejection; FOREIGN entry and arbitrary legal histories remain separate.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfForeignFallbackReject_savedInputs: transport original snapshot/native domains across an actual FOREIGN dry-run call before fallback, then reuse caught-rebuild/helper/tail results and bind the second dispatch path. Whole-D3 early guards remain distinct from adopting insertion followed by UF rejection. Native legal caller histories and BEFORE-domain derivations, other failure modes and execution totality remain open. DSU semantics, D1/D2 repair/caller, physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_TREE_FALLBACK_REJECT_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Fallback reject-state binding stale')
    print('Finite tree-edge fallback rejection binding passed; full/recursive scopes partial.')
