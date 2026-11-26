import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-seeded-register.py').read_text()
closed='Five roots derive native deletion parent fields/integer reads/non-tree guards from ordinary BEFORE hierarchy correspondence, convert actual mixed hierarchy histories to source semantic domains, and compose seeded graph/first-five current reads. Actual non-tree preparation skips capture, and actual whole DFS deletion preserves every original object and all owned tree/clock payloads using only BEFORE hierarchy memory and liveness.'
domain='Fixed-vertex root1 constructor/registration/seed and actual mixed calls, with explicit per-deletion BEFORE HierarchyMemory and semantic parent correspondence. Early-return field preservation is generic in labels and needs only StorageLive plus HierarchyMemory/non-tree parent, not graph/clock memory or SourceOuterMemory. No desired AFTER premise. Production of live hierarchies and Configurations is unproved.'
residual='Next sourceRedSeqDeletionBinderRun_hierarchyNonTree_fields: use the new hierarchy-only preparation/DFS frames, joint caller memory, callback region frame and skipped optional restore to preserve all tree/clock fields through either actual binder outcome; then compose paired graph removal and derived skipped cleanup. Remaining R01 needs producing common-label live Configuration/HierarchyMemory witnesses through legal mixed calls, not only conditional domain conversion. Whole D3/snapshot_binding, D1/D2/accepted repair/caller/totality/native/physical/cost, sorted rebuild semantics, prepared/unapplied UF correction and both-paper gates remain open.'
prefix='''import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,re,subprocess,hashlib,shutil
f=Path('lnf/formal')
modules=['SourceCallerHierarchyParentEntry','SourceCallerHierarchyNonTreeFields']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==5
'''
prefix+='closed='+repr(closed)+'\ndomain='+repr(domain)+'\nresidual='+repr(residual)+'\n'
prefix+='''reader=(f/'source_caller_seeded_history_reads_binding.py').read_text()
reader=reader.replace('import source_caller_rebuild_tuple_separation_binding as preceding','import source_caller_seeded_history_reads_binding as preceding')
reader=reader.replace("name = 'CALLER_REBUILD_TUPLE_SEPARATION_SOURCE_BINDING.json'", "name = 'CALLER_SEEDED_HISTORY_READS_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_SEEDED_HISTORY_READS_SOURCE_BINDING.json'", "path=FORMAL/'CALLER_HIERARCHY_PARENT_ENTRY_SOURCE_BINDING.json'")
reader=re.sub(r"    modules = .*\\n", "    modules = "+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\\n','ROOTS = '+repr(roots)+'\\n',reader,count=1)
reader=reader.replace('Versioned source binding for seeded fixed-vertex caller graph and first-five row reads.', 'Versioned binding for hierarchy-derived native deletion entry and non-tree fields.')
reader=reader.replace('Rebuild interval ancestry binding changed','Hierarchy parent entry binding changed').replace('Caller accepted next deletion source binding passed','Caller hierarchy parent entry source binding passed')
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
 reader=re.sub(r"        '"+key+r"': .*\\n",'        '+repr(key)+': '+repr(value)+',\\n',reader,count=1)
(f/'source_caller_hierarchy_parent_entry_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_hierarchy_parent_entry_binding.py'),'--write'],check=True)
'''
s=prefix+s[s.index('currentResult='):]
s=s.replace('witnesses/caller_rebuild_tuple_separation/CONTROLLER_AUDIT_BOUNDARY','witnesses/caller_seeded_history_reads/CONTROLLER_AUDIT_BOUNDARY')
s=s.replace("a=f/'witnesses/caller_seeded_history_reads'", "a=f/'witnesses/caller_hierarchy_parent_entry'")
s=s.replace("for attempt in range(1,2):\n p=Path('/tmp')/f'lnf-seeded-history-{attempt}.log';", "for logfile in ['lnf-hierarchy-entry-1.log','lnf-hierarchy-fields-1.log']:\n p=Path('/tmp')/logfile;")
s=s.replace("'passed_targets':['LNF.Reducible.SourceCallerSeededHistoryReads']", "'passed_targets':['LNF.Reducible.'+m for m in modules]")
s=s.replace("'attempts_per_target':[1]", "'attempts_per_target':[1,1]").replace("'compiled_per_pass':[1]", "'compiled_per_pass':[1,1]")
s=s.replace("'exact_cache_hits_per_pass':[404]", "'exact_cache_hits_per_pass':[int(re.search(r'(\\d+) exact cache hits',Path('/tmp',n).read_text()).group(1)) for n in ['lnf-hierarchy-entry-1.log','lnf-hierarchy-fields-1.log']]")
s=s.replace('turn189','turn190').replace('seeded graph and mixed-history first-five reads','hierarchy-derived deletion entry and non-tree fields')
s=s.replace('derived seeded graph and first-five mixed-history reads','hierarchy-derived native deletion entry and non-tree field preservation')
s=s.replace('one changed module/404 exact cache hits','two changed modules; exact cache counts retained in focused results')
s=s.replace('Two roots/versioned','Five roots/versioned').replace('One passing build log/SHA','Two passing build logs/SHA').replace('build log/SHA retained','both build logs/SHA retained')
s=s.replace('Registered two seeded graph and mixed-history read roots','Registered five hierarchy-derived deletion entry/non-tree roots')
s=s.replace('R01 seeded graph and mixed caller row-read domain','R01 hierarchy-derived deletion entry and whole non-tree DFS fields')
s=s.replace('Derive actual seeded graph reads and first-five live caller reads without AFTER premises','Derive native parent guards, then actual non-tree preparation/DFS frames from BEFORE hierarchy representation without SourceOuterMemory or AFTER premises')
s=s.replace('sourceRedSeqSeededHistory_semanticParentEntry','sourceRedSeqDeletionBinderRun_hierarchyNonTree_fields')
s=s.replace('Semantic labels stay fixed from actual registration and seed graph stages through the mixed caller trace. This derives native graph reads and first-five row reads, while Configuration and deletion parent guards remain explicit inputs. No offline/live DFS equivalence is assumed.', 'Native deletion parent guards are derived from ordinary BEFORE HierarchyMemory and semantic parent correspondence at the fixed live layout; current graph/row reads follow through actual represented histories. Non-tree DFS field preservation needs no graph/clock representation. Producing these BEFORE semantic witnesses for every legal history remains separate; no offline/live DFS equivalence is assumed.')
Path('/tmp/lnf-hierarchy-register.py').write_text(s)
