import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,sys,re
f=Path('lnf/formal');a=f/'witnesses/uf_rebuild_capture_links';sys.path.insert(0,str(f.resolve()))
import source_uf_rebuild_capture_links_binding as binding
products=binding.products()
assert (json.dumps(products,indent=2)+'\n').encode()==(f/'UF_REBUILD_CAPTURE_LINKS_SOURCE_BINDING.json').read_bytes()
roots=products['proof_roots'];assert len(roots)==9
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
for module in binding.MODULES:assert 'import LNF.Reducible.'+module in (f/'LNF.lean').read_text()
(a/'SOURCE_SCOPE_REVIEW.md').write_text(Path('/tmp/uf-capture-links-review.md').read_text())
paths=[f/'LNF/Reducible'/f'{module}.lean' for module in binding.MODULES]+[f/'source_uf_rebuild_capture_links_binding.py',f/'UF_REBUILD_CAPTURE_LINKS_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['create-uf-sweep-forest-frame.py','create-uf-sweep-forest-items.py','create-uf-rebuild-capture-links.py','prepare-uf-capture-links-metadata.py','lnf-uf-capture-links-register.py','lnf-uf-capture-links-register.log','validate-uf-capture-links.py','lnf-uf-sweep-forest-items-1.log']]
for path in paths:
 name=path.name+'.md';raw=path.read_bytes();(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,532),(1,534),(1,575)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS nine registered roots; finite composition binding and evidence hashes checked. Whole scopes partial; Goal active.')
