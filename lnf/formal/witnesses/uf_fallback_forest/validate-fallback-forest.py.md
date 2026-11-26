import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,sys,re
f=Path('lnf/formal');a=f/'witnesses/uf_fallback_forest';sys.path.insert(0,str(f.resolve()))
import source_uf_fallback_forest_binding as binding
products=binding.products()
assert (json.dumps(products,indent=2)+'\n').encode()==(f/'UF_FALLBACK_FOREST_SOURCE_BINDING.json').read_bytes()
roots=products['proof_roots'];assert len(roots)==5
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
for module in binding.MODULES:assert 'import LNF.Reducible.'+module in (f/'LNF.lean').read_text()
(a/'SOURCE_SCOPE_REVIEW.md').write_text(Path('/tmp/fallback-forest-review.md').read_text())
paths=[f/'LNF/Reducible'/f'{module}.lean' for module in binding.MODULES]+[f/'source_uf_fallback_forest_binding.py',f/'UF_FALLBACK_FOREST_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['create-fallback-attribute-frame.py','create-fallback-forest-receiver.py','create-fallback-forest-links.py','create-fallback-helper-forest.py','prepare-fallback-forest-metadata.py','lnf-fallback-forest-register.py','lnf-fallback-forest-register.log','validate-fallback-forest.py']]
paths += sorted(Path('/tmp').glob('lnf-fallback-attribute-frame-*.log')) + sorted(Path('/tmp').glob('lnf-fallback-forest-receiver-*.log')) + sorted(Path('/tmp').glob('lnf-fallback-forest-links-*.log')) + sorted(Path('/tmp').glob('lnf-fallback-helper-forest-*.log'))

for path in paths:
 name=path.name+'.md';raw=path.read_bytes();(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert all(x['compiled']>0 and x['exact_cache_hits']>0 for x in r['focused_builds'])
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS five registered roots; finite composition binding and evidence hashes checked. Whole scopes partial; Goal active.')
