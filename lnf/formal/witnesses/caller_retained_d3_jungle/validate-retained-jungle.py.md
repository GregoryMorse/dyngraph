import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,sys,re
f=Path('lnf/formal');a=f/'witnesses/caller_retained_d3_jungle';sys.path.insert(0,str(f.resolve()))
import source_caller_retained_d3_jungle_binding as binding
assert (json.dumps(binding.products(),indent=2)+'\n').encode()==(f/'CALLER_RETAINED_D3_JUNGLE_SOURCE_BINDING.json').read_bytes()
modules=binding.MODULES
roots=binding.products()['proof_roots'];assert len(roots)==2
ledger=json.loads((f/'claims.json').read_text());rows=[r for r in ledger['claims'] if r['id'] in ['red:inline:dfs_d3','red:inline:snapshot_binding']]
for row in rows:
 assert row['status']!='verified'
 if row['id']=='red:inline:dfs_d3': row['proof_roots'].extend(r for r in roots if r not in row['proof_roots'])
 for root in roots:assert root in row['proof_roots']
with (f/'claims.json').open('w') as out:json.dump(ledger,out,indent=2);out.write('\n')
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
for root in roots:assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
review=Path('/tmp/retained-jungle-review.md').read_text();(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
note='\n\nDetailed domain review: witnesses/caller_retained_d3_jungle/SOURCE_SCOPE_REVIEW.md corrects the stale constructor-layout next step: finite entry layout/Jungle already follow from passed constructedOuterJungle/seedOuterJungle. This batch closes retained chronological history to current literal Jungle guards. It does not close adopting/tree-deleting history or Configuration validity for arbitrary seed edges. Next is UF sweep/counter snapshot preservation and actual capture/restore caller.\n'
for name in ['DFS_D3_REVIEW.md','UF_D3_CLOSURE_PATH.md','ROOT_LIST_LABELS_REVIEW.md']:
 with (f/name).open('a') as out:out.write(note)
paths=[f/'LNF/Reducible'/f'{m}.lean' for m in modules]+[f/'source_caller_retained_d3_jungle_binding.py',f/'CALLER_RETAINED_D3_JUNGLE_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['create-retained-jungle.py','create-seeded-retained-jungle.py','SourceCallerRetainedD3JungleGuards.failed1.lean','lnf-retained-jungle-1.log','lnf-retained-jungle-register.py','lnf-retained-jungle-register.log','validate-retained-jungle.py']]
for path in paths:
 name=path.name+'.md';raw=path.read_bytes();(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for path in a.glob('*.sha256.md'):
 sha,name=path.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,700),(1,701)]
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS two registered Lean roots; finite binding and evidence hashes checked. Whole scopes partial; Goal active.')
