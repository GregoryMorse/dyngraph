import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_init_normal';source=f/'LNF/Reducible/SourceUfInitNormal.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_init_normal_binding as leaf
assert (json.dumps(leaf.products(),indent=2)+'\n').encode()==(f/'UF_INIT_NORMAL_SOURCE_BINDING.json').read_bytes()
names=['sourceUfInit_normalStorage','sourceUfInit_normalResultFields'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfInitNormal' in (f/'LNF.lean').read_text()
review=Path('/tmp/uf-init-domain-review.md').read_text()
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
paths=[source,f/'source_uf_init_normal_binding.py',f/'UF_INIT_NORMAL_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['create-uf-init-normal.py','SourceUfInitNormal.failed1.lean','lnf-uf-init-normal-1.log','lnf-uf-init-normal-register.py','lnf-uf-init-normal-register.log','validate-uf-init-normal.py']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,535)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: actual UF initializer/rebuild storage/six result refs; two roots registered, finite binding/evidence hashes checked. Semantic constructor/history domain, library realization, recursive gate and whole D3 remain open. Goal active.')
