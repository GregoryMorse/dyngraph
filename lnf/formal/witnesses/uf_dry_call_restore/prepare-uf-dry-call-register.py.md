import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-dry-run-register.py').read_text()
s=s.replace("modules=['SourceUfDryRunExtend']","modules=['SourceUfDryRunRestore','SourceUfDryCall']").replace('assert len(roots)==5','assert len(roots)==4')
start=s.index('closed=');end=s.index('reader=',start)
s=s[:start]+'''closed='Four roots derive forest/order and every original item parent/rank restoration through the actual capture, selected registration, paired edge insertion, DFS and finite dry-run prefix. Actual insert_edge back/cross dispatch and fresh singleton {x} argument allocation now bind the callee; saved native/outer contents and ownership are derived through that allocation and every finite normal dry-run outcome. Forest clear/update and saved-link value-loop restore allow changed probe parent/rank state.'
domain='Prepared unapplied UF correction; unchanged original, plain-integer containers, finite normal runs, fixed-vertex paper scope. Original BEFORE maintained DFS/successor storage, predecessor registry, admissible loop/self roles, lp/forest ownership and payload/item typing; complete original forest order for all-item conclusion. Actual capture/registration/add/DFS, source-selected dry call and forest/link restore subphase. UF-specific DFS entry Jungle/graph/all17-read and complete self/operand/semantic-address domains remain explicit gaps. No desired AFTER, protection oracle or SourceOuterMemory premise.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryCall_restorePrefix_savedInputs: use actual prefix scalar-write, owner and array/dictionary frame lemmas to carry derived saved inputs through outer/inner unpack and three original-reference assignments; derive actual receiver binding. Then compose old-row restoration, interleaves and whole helper order; bind fallback/full-sweep/rebuild, candidate-edge/fresh-key cleanup and direct/fallback/exception rejection. UF-specific DFS entry/read/self/operand layout, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. Original kernel witness retained.'
''' +s[end:]
start=s.index('reader=');end=s.index("observed=json.loads",start)
s=s[:start]+'''reader=(f/'source_uf_dry_run_extend_binding.py').read_text()
reader=reader.replace('import source_uf_registration_dfs_probe_binding as preceding','import source_uf_dry_run_extend_binding as preceding')
reader=reader.replace("name = 'UF_REGISTRATION_DFS_PROBE_SOURCE_BINDING.json'","name = 'UF_DRY_RUN_EXTEND_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_DRY_RUN_EXTEND_SOURCE_BINDING.json'","path=FORMAL/'UF_DRY_CALL_RESTORE_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\\n','ROOTS = '+repr(roots)+'\\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\\n",'        '+repr(key)+': '+repr(value)+',\\n',reader,count=1)
# Freeze the exact dispatch/call sequence and actual restore-helper source.
uf=Path('lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_text()
import ast
parsed=ast.parse(uf);cls=next(n for n in parsed.body if isinstance(n,ast.ClassDef) and n.name=='UFHybridLNF')
insert=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='insert_edge')
dispatch=ast.unparse(ast.Module(body=insert.body[11:15],type_ignores=[]))
restore=ast.unparse(next(n for n in parsed.body if isinstance(n,ast.FunctionDef) and n.name=='_restore_uf_insertion'))
extra="    dispatchTemplate=ast.parse("+repr(dispatch)+").body\\n    require([digest(n) for n in insertion.body[11:15]]==[digest(n) for n in dispatchTemplate], 'Exact dry-call dispatch or singleton argument changed')\\n    restoreTemplate=ast.parse("+repr(restore)+").body[0]\\n    restoreActual=next(n for n in ast.parse(ufSource).body if isinstance(n,ast.FunctionDef) and n.name=='_restore_uf_insertion')\\n    require(digest(restoreActual)==digest(restoreTemplate),'Exact restore-helper order changed')\\n"
reader=reader.replace('    dfsRaw=',extra+'    dfsRaw=',1)
dfs=ast.parse(Path('dfs.py').read_bytes());names=['do_isCrossEdge','do_isBackCrossEdge','do_isForwardCrossEdge']
helpers=[ast.unparse(next(n for n in dfs.body if isinstance(n,ast.FunctionDef) and n.name==name)) for name in names]
extra=''
for name,template in zip(names,helpers):
    extra+="    require(digest(functions["+repr(name)+"])==digest(ast.parse("+repr(template)+").body[0]), 'Exact cross helper changed: "+name+"')\\n"
reader=reader.replace('    insertionNames=',extra+'    insertionNames=',1)
reader=reader.replace("'prepared_dry_run_ast_sha256':", "'dry_call_dispatch_ast_sha256': [digest(n) for n in dispatchTemplate], 'restore_helper_ast_sha256': digest(restoreActual), 'prepared_dry_run_ast_sha256':")
(f/'source_uf_dry_call_restore_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_dry_call_restore_binding.py'),'--write'],check=True)
''' +s[end:]
s=s.replace('witnesses/uf_registration_dfs_probe/CONTROLLER_AUDIT_BOUNDARY.json','witnesses/uf_dry_run_extend/CONTROLLER_AUDIT_BOUNDARY.json')
s=s.replace("a=f/'witnesses/uf_dry_run_extend'","a=f/'witnesses/uf_dry_call_restore'")
s=s.replace("['lnf-uf-dry-run-2.log']","['lnf-uf-dry-restore-1.log','lnf-uf-dry-call-1.log']")
start=s.index("raw=Path('/tmp/lnf-uf-dry-run-1.log')");end=s.index("dump(a/'FOCUSED_RESULTS.json'",start);s=s[:start]+s[end:]
s=s.replace('One changed module passed with exact cache reuse. Five theorem roots.', 'Two changed modules passed first checks with exact cache reuse. Four theorem roots.')
s=s.replace('turn224','turn225').replace('Five roots','Four roots').replace('five roots','four roots').replace("'registered_new_roots':5","'registered_new_roots':4")
s=s.replace('actual UF dry-run saved-input protection','actual UF dry-call and forest/link restore').replace('UF dry-run saved-input protection','UF dry-call and forest/link restore')
s=s.replace('Acceptance met for derived complete saved inputs through all finite normal dry-run outcomes after the actual capture/registration/edge/DFS prefix.', 'Acceptance met for source-selected dry-call saved inputs and forest/link restore subphase after the actual prefix; whole helper ordering remains open.')
s=s.replace('One changed target passed','Two changed targets passed').replace('one changed module, all logs/SHA','two changed modules, all logs/SHA')
s=s.replace('sourceUfDryRunExtend_restore_forest','sourceUfDryCall_restorePrefix_savedInputs')
s=s.replace("print('Registered actual UF endpoint selection and complete registration loop; Goal active.')","print('Registered actual UF dry dispatch, singleton argument, saved inputs and forest/link restore; Goal active.')")
Path('/tmp/lnf-uf-dry-call-register.py').write_text(s)
