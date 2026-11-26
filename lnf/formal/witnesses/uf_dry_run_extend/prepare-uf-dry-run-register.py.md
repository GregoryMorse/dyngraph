import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import ast,re
f=Path('lnf/formal')
closed='Actual _dry_run_extend source semantics cover fresh body/work sets, arbitrary present pop, potentially compressing lp.find, head/body skip, FOREIGN, ESCAPE, body add and exact self/back-edge predecessor scan. Five roots derive dictionary/array heap and owner frames, every native saved payload, saved memory/row registries, outer tuple/link-list/row ownership and contents; the final root composes the original capture/selected registration/paired add/actual DFS prefix with dry-run, for every finite normal outcome.'
domain='Prepared UF correction, unchanged original; logical plain-integer native containers and finite normal runs. Original ordinary BEFORE maintained DFS/successor storage, predecessor registry, admissible loop/self roles, lp/forest ownership and original payload/item typing. Actual capture/selected registration/paired add/DFS/dry-run. Existing DFS adapter entry Jungle/graph/all17 read domain is explicit and not yet derived for UF; dry-run head/seeds caller dispatch and full self/operand/address binding remain open. No desired AFTER, protection oracle or SourceOuterMemory premise. Fixed-vertex paper scope retained.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryRunExtend_restore_forest: compose original capture-derived forest/order/link coverage, complete prefix/dry-run saved inputs and existing clear/update plus saved-value loop to recover every original parent/rank without unchanged AFTER premises. Then bind exact insert_edge dry-run dispatch/head/seeds, fallback/full-sweep/rebuild probes, complete restore-helper order and candidate-edge/fresh-key cleanup/direct/fallback/exception rejection. UF-specific DFS entry Jungle/read/self/operand domain, D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open; correction prepared/unapplied, original kernel witness retained.'
s=Path('/tmp/lnf-uf-registration-dfs-register.py').read_text()
s=s.replace("modules=['SourceUfDfsLinkFrame','SourceUfRegistrationDfsProbe']","modules=['SourceUfDryRunExtend']").replace('assert len(roots)==2','assert len(roots)==5')
for key,value in [('closed',closed),('domain',domain),('residual',residual)]:s=re.sub(r'^'+key+r'=.*\n',key+'='+repr(value)+'\n',s,count=1,flags=re.M)
a=s.index('reader=(f/');b=s.index('observed=json.loads',a)
# Build exact entire dry-run function template before source binding executes.
source=ast.parse((f/'corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_text());cls=next(n for n in source.body if isinstance(n,ast.ClassDef) and n.name=='UFHybridLNF');fn=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='_dry_run_extend');template=ast.unparse(fn)
body='''reader=(f/'source_uf_registration_dfs_probe_binding.py').read_text()
reader=reader.replace('import source_uf_registration_operations_restore_binding as preceding','import source_uf_registration_dfs_probe_binding as preceding')
reader=reader.replace("name = 'UF_REGISTRATION_OPERATIONS_RESTORE_SOURCE_BINDING.json'","name = 'UF_REGISTRATION_DFS_PROBE_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'UF_REGISTRATION_DFS_PROBE_SOURCE_BINDING.json'","path=FORMAL/'UF_DRY_RUN_EXTEND_SOURCE_BINDING.json'")
reader=re.sub(r'    modules = .*\\n','    modules = '+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\\n','ROOTS = '+repr(roots)+'\\n',reader,count=1)
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
    reader=re.sub(r"        '"+key+r"': .*\\n",'        '+repr(key)+': '+repr(value)+',\\n',reader,count=1)
'''
body+='dryTemplate='+repr(template)+'\n'
body+='''extra="    dryTemplate = ast.parse("+repr(dryTemplate)+").body[0]\\n    dryActual = next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='_dry_run_extend')\\n    require(digest(dryActual)==digest(dryTemplate),'Exact UF dry-run source order or guard changed')\\n    commonRaw=(REPO/'lnf/lnf_common.py').read_bytes()\\n    require(hashlib.sha256(commonRaw).hexdigest()=="+repr(__import__('hashlib').sha256((Path('lnf/lnf_common.py')).read_bytes()).hexdigest())+",'Frozen common constants changed')\\n    constants=ast.parse(commonRaw).body[1]\\n    require(isinstance(constants,ast.Assign) and ast.literal_eval(constants.value)==(0,1,2,3),'NONHEADER/REDUCIBLE constants changed')\\n"
reader=reader.replace('    dfsRaw=',extra+'    dfsRaw=',1)
reader=reader.replace("'prepared_candidate_dfs_statements_ast_sha256':", "'prepared_dry_run_ast_sha256': digest(dryActual), 'dry_run_return_binding': 'OK returns body; FOREIGN and ESCAPE return None; body index is the actual internal fresh set', 'common_constants_source_sha256': hashlib.sha256(commonRaw).hexdigest(), 'prepared_candidate_dfs_statements_ast_sha256':")
(f/'source_uf_dry_run_extend_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_dry_run_extend_binding.py'),'--write'],check=True)
'''
s=s[:a]+body+s[b:]
s=s.replace("witnesses/caller_d3_current_outer/CONTROLLER_AUDIT_BOUNDARY.json","witnesses/uf_registration_dfs_probe/CONTROLLER_AUDIT_BOUNDARY.json").replace("witnesses/uf_registration_dfs_probe';a.mkdir","witnesses/uf_dry_run_extend';a.mkdir")
s=s.replace("['lnf-uf-dfs-link-frame-1.log','lnf-uf-registration-dfs-1.log']","['lnf-uf-dry-run-2.log']")
s=s.replace('turn223','turn224').replace('two changed modules','one changed module').replace('Two changed targets','One changed target').replace('Two changed modules','One changed module').replace('Two theorem roots','Five theorem roots').replace('Two roots','Five roots').replace('two roots','five roots')
s=s.replace('complete saved inputs through selected registration, paired candidate edge insertion and actual incremental DFS','complete saved inputs through all finite normal dry-run outcomes after the actual capture/registration/edge/DFS prefix')
s=s.replace('actual UF capture/registration/forest restore','actual UF dry-run saved-input protection').replace('UF capture, complete registration and forest/link restore','UF dry-run saved-input protection')
s=s.replace('UF registration/restore composition','UF dry-run/restore composition').replace("'registered_new_roots':2","'registered_new_roots':5").replace("'next_lemma':'sourceUfDryRunExtend_savedInputs'","'next_lemma':'sourceUfDryRunExtend_restore_forest'")
s=s.replace("'acceptance':'Derive all captured native payload and outer tuple/link-list/row contents through actual registration, paired candidate add and incremental DFS; explicit adapter entry domain retained'","'acceptance':'Derive every saved native/outer content and ownership through finite actual dry-run outcomes and actual prefix; explicit adapter domain retained'")
s=s.replace('Acceptance met for derived complete saved inputs through selected registration, paired candidate edge insertion and actual incremental DFS. Two changed targets','Acceptance met for complete saved-input protection through actual finite dry-run outcomes. One changed target')
s=s.replace('all logs/SHA and exact cache counts retained. Two roots','all logs/SHA and exact cache counts retained. Five roots')
# Retain failed syntax diagnostic as evidence too, without pretending it passed.
pos=s.index('dump(a/\'FOCUSED_RESULTS.json\'')
s=s[:pos]+"raw=Path('/tmp/lnf-uf-dry-run-1.log').read_bytes();(a/'lnf-uf-dry-run-1.log.md').write_bytes(raw);(a/'lnf-uf-dry-run-1.log.md.sha256.md').write_text(hashlib.sha256(raw).hexdigest()+'  lnf-uf-dry-run-1.log.md\\n')\n"+s[pos:]
s=s.replace('Two changed modules passed with exact cache reuse. Two theorem roots. Actual selected registration, paired edge insertion and complete incremental DFS composed; no whole Configuration correctness asserted.','One changed module passed with exact cache reuse after a failed syntax check. Five roots; finite actual dry-run and prefix composed. No whole Configuration correctness asserted.')
s=s.replace('Two changed modules passed with exact cache reuse. Five theorem roots. Actual selected registration, paired edge insertion and complete incremental DFS composed; no whole Configuration correctness asserted.','One changed module passed with exact cache reuse after a failed syntax check. Five roots; finite actual dry-run and prefix composed. No whole Configuration correctness asserted.')
Path('/tmp/lnf-uf-dry-run-register.py').write_text(s)
