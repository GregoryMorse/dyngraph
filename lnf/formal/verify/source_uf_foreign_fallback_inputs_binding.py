"""Finite actual UF rebuild, registration restoration and caller row-domain composition."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import ast,hashlib,json,re
from source_dfs_d3_binding import FORMAL,REPO,require
MODULES=['SourceUfForeignFallbackInputs', 'SourceUfForeignFallbackCounter']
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
    foreign=next(n for n in insertion.body if isinstance(n,ast.If) and ast.unparse(n.test)=="verdict == 'FOREIGN'")
    require(len(foreign.body)==1 and ast.unparse(foreign.body[0])=='return fallback()','FOREIGN fallback call changed')
    dry=next(n for n in insertion.body if isinstance(n,ast.Assign) and isinstance(n.value,ast.Call) and ast.unparse(n.value.func)=='self._dry_run_extend')
    require(len(dry.targets)==1 and isinstance(dry.targets[0],ast.Tuple) and [n.id for n in dry.targets[0].elts]==['verdict','body'] and ast.unparse(dry.value)=='self._dry_run_extend(head, {x})','Actual dry-run argument/unpack changed')
    escape=next(n for n in insertion.body if isinstance(n,ast.If) and ast.unparse(n.test)=="verdict == 'ESCAPE'")
    require(ast.unparse(escape.body[0])=='return reject()' and insertion.body.index(dry)<insertion.body.index(escape)<insertion.body.index(foreign),'Verdict dispatch order changed')
    branch_ast['foreign_guard']=hashlib.sha256(ast.dump(foreign,include_attributes=False).encode()).hexdigest()
    branch_ast['dry_call']=hashlib.sha256(ast.dump(dry,include_attributes=False).encode()).hexdigest()
    predecessors={};modules={}
    for name in ['UF_TREE_FALLBACK_REJECT_SOURCE_BINDING.json']:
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
    require(len(roots)==3,'Wrong public root inventory')
    require(all(sha(REPO/p)==h for p,h in sources.items()),'Sources changed during check')
    return {'schema_version':1,'prepared_branch_ast_sha256':branch_ast,'claim_id':'red:inline:snapshot_binding','status':'finite_composition_checked_recursive_ancestor_pending','source_sha256':sources,'checked_predecessor_files_sha256':predecessors,'lean_modules_sha256':modules,'proof_roots':roots,'scope':'sourceUfDryCall_graphRegistry derives graph dictionary/row registry and dictionary equality through every actual dry-call outcome. sourceUfForeignFallbackReject_savedInputs derives saved native memory, outer owners, payload/tuple/list/link contents from original capture/registration/insertion/DFS through actual FOREIGN dry call, fallback increment/cost, failed rebuild and conditional cleanup. sourceUfForeignFallbackReject_originalCounterAndCompletion derives final original rejected_ops+1 and logical completion through that dry call, failed fallback, cleanup, full helper and reject tail.','before_domain':'Fixed registered-vertex edge-update scope. Saved-input root uses original native maintained-backend/both graph registries, parent/type/caller ownership and exclusions, native loop-parent type/distinctness, forest ownership, payload reads/typed items, actual capture/registration/paired insertion/DFS/FOREIGN dry call/fallback/cleanup. Counter root uses original native backend/graphs, caller owner/non-frame token, counter read, native endpoint rows, actual fixed-vertex preamble and chronological runs. Generic graph root allows every dry-call outcome with only native BEFORE graph registry. No desired AFTER reads, owners, memory, contents or frames, SourceOuterMemory or unchanged-state premise.','native_boundary':'Actual FOREIGN dry-call followed by fallback increment/failure/cleanup; saved helper inputs and original counter/completion, not full restored snapshot or catch dispatch.','whole_scope_closed':False,'correction_applied':False,'recursive_source_binding_validation':'pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate','residual':'R01/D3/snapshot_binding partial. Next sourceUfForeignFallbackReject_restoreHelper_observations: bind original helper receivers and saved rows through actual FOREIGN dry call plus failed fallback, then compose full original graph/backend snapshot observations and concrete FOREIGN catch dispatch. Current saved-input root stops before the full helper; counter root proves only counter/completion. Native legal caller histories/BEFORE-domain derivations, other failures, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers remain open. Recursive gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.'}
if __name__=='__main__':
    import resource,argparse
    resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
    p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
    raw=(json.dumps(products(),indent=2)+'\n').encode();path=FORMAL/'UF_FOREIGN_FALLBACK_INPUTS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(raw)
    else:require(path.read_bytes()==raw,'Fallback reject-state binding stale')
    print('Finite FOREIGN fallback inputs binding passed; full/recursive scopes partial.')
