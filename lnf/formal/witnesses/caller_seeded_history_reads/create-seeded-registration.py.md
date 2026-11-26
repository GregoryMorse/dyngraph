import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-separation-register.py').read_text()
closed='Two roots derive key coverage and non-set heap frames through actual paired seed additions, then compose constructor/registration/seed graph reads with actual mixed semantic caller histories to derive chronological graph contents and current first-five field/row reads at the live caller layout.'
domain='Actual root1 constructor, registration covering fixed injective vertex labels, paired seed graph additions and actual finite mixed caller executions. Semantic BEFORE Configurations, edge/root correspondence and deletion parent guards remain explicit per call. No SourceOuterMemory or desired AFTER premise; seed graph stages do not establish live DFS Jungle correctness.'
residual='Next sourceRedSeqSeededHistory_semanticParentEntry: derive the deletion parent-field/key binding from current constructor/history row reads and an explicit live Configuration correspondence; identify the exact remaining semantic parent correspondence clause rather than assume AFTER reads. Remaining R01 requires producing common-label live Configuration/Jungle entry witnesses across legal mixed calls and all seventeen reads; offline rebuilt Jungle is not the live caller state. Whole D3/snapshot_binding, D1/D2/accepted repair/caller/totality/native/physical/cost, sorted rebuild semantics, prepared/unapplied UF correction and both-paper gates remain open.'
prefix='''import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,re,subprocess,hashlib,shutil
f=Path('lnf/formal')
modules=['SourceCallerSeededHistoryReads']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert len(roots)==2
'''
prefix+='closed='+repr(closed)+'\ndomain='+repr(domain)+'\nresidual='+repr(residual)+'\n'
prefix+='''reader=(f/'source_caller_rebuild_tuple_separation_binding.py').read_text()
reader=reader.replace('import source_caller_deletion_nontree_fields_binding as preceding','import source_caller_rebuild_tuple_separation_binding as preceding')
reader=reader.replace("name = 'CALLER_DELETION_NONTREE_FIELDS_SOURCE_BINDING.json'", "name = 'CALLER_REBUILD_TUPLE_SEPARATION_SOURCE_BINDING.json'")
reader=reader.replace("path=FORMAL/'CALLER_REBUILD_TUPLE_SEPARATION_SOURCE_BINDING.json'", "path=FORMAL/'CALLER_SEEDED_HISTORY_READS_SOURCE_BINDING.json'")
reader=re.sub(r"    modules = .*\\n", "    modules = "+repr(modules)+" + list(json.loads(raw)['lean_modules_sha256'])\\n",reader,count=1)
reader=re.sub(r'ROOTS = .*\\n','ROOTS = '+repr(roots)+'\\n',reader,count=1)
reader=reader.replace('Versioned binding distinguishing the offline rebuilt DFS tuple from the live caller tuple.', 'Versioned source binding for seeded fixed-vertex caller graph and first-five row reads.')
for key,value in [('domain',domain),('closed_clause',closed),('residual',residual)]:
 reader=re.sub(r"        '"+key+r"': .*\\n",'        '+repr(key)+': '+repr(value)+',\\n',reader,count=1)
(f/'source_caller_seeded_history_reads_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_caller_seeded_history_reads_binding.py'),'--write'],check=True)
'''
s=prefix+s[s.index('currentResult='):]
s=s.replace('witnesses/caller_deletion_nontree_fields/CONTROLLER_AUDIT_BOUNDARY','witnesses/caller_rebuild_tuple_separation/CONTROLLER_AUDIT_BOUNDARY')
s=s.replace("a=f/'witnesses/caller_rebuild_tuple_separation'", "a=f/'witnesses/caller_seeded_history_reads'")
s=s.replace('range(1,3)','range(1,2)').replace('lnf-rebuild-separation-', 'lnf-seeded-history-')
s=s.replace('SourceCallerRebuildTupleSeparation','SourceCallerSeededHistoryReads')
s=s.replace("'attempts_per_target':[2]", "'attempts_per_target':[1]").replace("'compiled_per_pass':[1,1]", "'compiled_per_pass':[1]").replace("'exact_cache_hits_per_pass':[635,635]", "'exact_cache_hits_per_pass':[404]")
s=s.replace('First three roots passed; added the complete mixed caller-history instantiation and rechecked the meaningful edit, also passed.', 'First changed-target build passed; no premise weakening.')
s=s.replace('635','404').replace('turn188','turn189')
s=s.replace('offline rebuild/live caller tuple separation','seeded graph and mixed-history first-five reads')
s=s.replace('Acceptance met for original tree and interval/reverse object preservation through complete accepted non-tree deletion, without AFTER oracle.', 'Acceptance met for derived seeded graph and first-five mixed-history reads without AFTER oracle.')
s=s.replace('after correcting elaboration errors; both passing build logs/SHA retained','on the first attempt; build log/SHA retained')
s=s.replace('Four roots/versioned','Two roots/versioned').replace('Two passing build logs/SHA','One passing build log/SHA')
s=s.replace('Registered four offline rebuild/live caller separation roots','Registered two seeded graph and mixed-history read roots')
s=s.replace('R01 actual offline rebuild/live caller tuple identity review','R01 seeded graph and mixed caller row-read domain')
s=s.replace('Derive existing caller private ownership and fresh rebuild return separation after actual source histories','Derive actual seeded graph reads and first-five live caller reads without AFTER premises')
s=s.replace('sourceCallerSeedEdges_keyCoverageGraphFrame','sourceRedSeqSeededHistory_semanticParentEntry')
s=s.replace('The offline rebuilt DFS return tuple and original caller tuple have different addresses; no source rebind identifies their layouts or Jungles. Existing complete mixed caller histories derive live tuple operands BEFORE the oracle. Mutable payload preservation and semantic equivalence remain separate.', 'Semantic labels stay fixed from actual registration and seed graph stages through the mixed caller trace. This derives native graph reads and first-five row reads, while Configuration and deletion parent guards remain explicit inputs. No offline/live DFS equivalence is assumed.')
Path('/tmp/lnf-seeded-register.py').write_text(s)
