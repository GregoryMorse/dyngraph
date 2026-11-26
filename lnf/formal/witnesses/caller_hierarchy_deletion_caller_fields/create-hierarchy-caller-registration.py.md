import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-seeded-register.py').read_text()
closed='Three roots transport ordinary hierarchy memory through owned tree frames, compose joint caller/graph/tree/clock frames through both actual non-tree binder outcomes, and prove complete accepted non-tree caller deletion preserves hierarchy plus every tree/interval/reverse attribute and old owned subscript. Updated graph reads and exact removed-edge membership are derived; surviving incidence forces actual cleanup to skip.'
domain='Fixed semantic vertices, BEFORE joint caller memory/graph domain, aligned layout, HierarchyMemory and GraphInputReads; Configuration parent correspondence, edge inclusion and rootedness, semantic non-tree edge, actual returned-true deletion execution. No SourceOuterMemory, clock representation, desired AFTER state/read or assumed cleanup outcome. Ordinary BEFORE semantic representation remains required, not produced for every legal history.'
residual='Next sourceRedSeqNonTreeDeletionHistory_hierarchyFields: induct actual non-tree deletion calls from ONE initial hierarchy, transporting its derived frame instead of requiring native hierarchy reads at every step; derive current graph reads/exact chronological edge removals. Pure per-step rooted Configurations and common parent correspondence remain explicit until D1/D2 validity is available. Review whole D3 against actual non-adoption and non-tree wording; snapshot_binding remains next. R01 initial/legal mixed-history witness production, D1/D2/accepted repair/caller/totality/native/physical/cost, sorted rebuild semantics, prepared/unapplied UF correction and both-paper gates remain open.'
prefix='''import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,re,subprocess,hashlib,shutil
f=Path('lnf/formal')
modules=['SourceCallerHierarchyDeletionCallerFields']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==3
'''
prefix+='closed='+repr(closed)+'\ndomain='+repr(domain)+'\nresidual='+repr(residual)+'\n'
prefix+='''reader=(f/'source_caller_hierarchy_parent_entry_binding.py').read_text()
reader=reader.replace('import source_caller_seeded_history_reads_binding as preceding','import source_caller_hierarchy_parent_entry_binding as preceding')
reader=reader.replace("name = 'CALLER_SEEDED_HISTORY_READS_SOURCE_BINDING.json'", "name = 'CALLER_HIERARCHY_PARENT_ENTRY_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_HIERARCHY_PARENT_ENTRY_SOURCE_BINDING.json'", "path=FORMAL/'CALLER_HIERARCHY_DELETION_CALLER_FIELDS_SOURCE_BINDING.json'")
reader=re.sub(r"    modules = .*\\n", "    modules = "+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\\n','ROOTS = '+repr(roots)+'\\n',reader,count=1)
reader=reader.replace('Versioned binding for hierarchy-derived native deletion entry and non-tree fields.', 'Versioned binding for complete actual non-tree deletion caller fields and graph reads.')
reader=reader.replace('Hierarchy parent entry binding changed','Hierarchy deletion caller fields binding changed').replace('Caller hierarchy parent entry source binding passed','Caller hierarchy deletion caller fields source binding passed')
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
 reader=re.sub(r"        '"+key+r"': .*\\n",'        '+repr(key)+': '+repr(value)+',\\n',reader,count=1)
(f/'source_caller_hierarchy_deletion_caller_fields_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_hierarchy_deletion_caller_fields_binding.py'),'--write'],check=True)
'''
s=prefix+s[s.index('currentResult='):]
s=s.replace('witnesses/caller_rebuild_tuple_separation/CONTROLLER_AUDIT_BOUNDARY','witnesses/caller_hierarchy_parent_entry/CONTROLLER_AUDIT_BOUNDARY')
s=s.replace("a=f/'witnesses/caller_seeded_history_reads'", "a=f/'witnesses/caller_hierarchy_deletion_caller_fields'")
s=s.replace('for attempt in range(1,2):','for attempt in range(1,4):').replace('lnf-seeded-history-', 'lnf-hierarchy-caller-')
s=s.replace('SourceCallerSeededHistoryReads','SourceCallerHierarchyDeletionCallerFields')
s=s.replace("'attempts_per_target':[1]", "'attempts_per_target':[3]")
s=s.replace("'exact_cache_hits_per_pass':[404]", "'exact_cache_hits_per_pass':[int(re.search(r'(\\d+) exact cache hits',Path('/tmp/lnf-hierarchy-caller-3.log').read_text()).group(1))]")
s=s.replace('First changed-target build passed; no premise weakening.', 'Reserved identifier and state placeholder corrected, then explicit existing graph-frame import added; no premise weakening. All attempts retained.')
s=s.replace('turn189','turn191').replace('seeded graph and mixed-history first-five reads','complete non-tree caller field preservation')
s=s.replace('derived seeded graph and first-five mixed-history reads','complete accepted non-tree caller field preservation and exact graph update')
s=s.replace('one changed module/404 exact cache hits','one changed module; exact cache count retained in focused results')
s=s.replace('on the first attempt; build log/SHA retained','after elaboration/import corrections; all three attempt logs/SHA retained')
s=s.replace('Two roots/versioned','Three roots/versioned').replace('One passing build log/SHA','Three attempt logs/SHA')
s=s.replace('Registered two seeded graph and mixed-history read roots','Registered three complete non-tree caller field/graph roots')
s=s.replace('R01 seeded graph and mixed caller row-read domain','R01 complete non-tree deletion caller field and current graph scope')
s=s.replace('Derive actual seeded graph reads and first-five live caller reads without AFTER premises','Derive complete accepted non-tree deletion field preservation, skipped cleanup and current graph reads from ordinary BEFORE hierarchy without SourceOuterMemory or AFTER premises')
s=s.replace('sourceRedSeqSeededHistory_semanticParentEntry','sourceRedSeqNonTreeDeletionHistory_hierarchyFields')
s=s.replace('Semantic labels stay fixed from actual registration and seed graph stages through the mixed caller trace. This derives native graph reads and first-five row reads, while Configuration and deletion parent guards remain explicit inputs. No offline/live DFS equivalence is assumed.', 'Complete actual non-tree deletion now preserves ordinary hierarchy and all original tree/clock fields at the same labels/layout; actual cleanup identity and new graph contents are derived. BEFORE hierarchy/Configuration production across all legal mixed histories remains separate. No offline/live DFS equivalence or unchanged AFTER state is assumed.')
Path('/tmp/lnf-hierarchy-caller-register.py').write_text(s)
