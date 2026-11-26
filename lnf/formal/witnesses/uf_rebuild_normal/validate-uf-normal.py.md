import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_rebuild_normal';source=f/'LNF/Reducible/SourceUfRebuildNormal.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_rebuild_normal_binding as leaf
assert (json.dumps(leaf.products(),indent=2)+'\n').encode()==(f/'UF_REBUILD_NORMAL_SOURCE_BINDING.json').read_bytes()
names=['sourceUfRebuild_normalStorage','sourceUfRebuild_normalResultFields'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfRebuildNormal' in (f/'LNF.lean').read_text()
review='# R01 turn270: complete actual normal UF rebuild composition\n\nExact claim: sourceUfRebuild_normalStorage composes SAME chronological actual DFS,\ncomplete UF normal sweep/return/unpack/receiver assignments and native counter\nsuffix, deriving caller DFS/graph storage and private receiver ownership.\nsourceUfRebuild_normalResultFields derives all six final receiver refs: dfs_tree,\ndfs_int, dfs_revint, lp, loopParent, looptype. No endpoint substitution.\n\nDomain: ordinary BEFORE StorageLive, succ/pred graph-cell registries, private\nreceiver ownership and pred field plus actual normal rebuild run. BEFORE pred\nread binds actual caller storage; actual DFS return supplies new DFS refs and\nordinary storage at real sweep boundary. Whole sweep private memory retains\nBEFORE receiver object; three lp/loopParent/looptype writes preserve DFS names.\nCounter-suffix frames retain all six names. Native allocations, loops, tuple\nreads and ordered writes supply chronological endpoints; no desired AFTER reads,\nframe/contents/ownership/domain, SourceOuterMemory or semantic result oracle.\nNormal execution only. Exception/ValueError remains separate.\n\nAcceptance: first focused Lean4.35.0-rc3 target passed, 1 compiled/534 exact cache\nhits. Two roots/import/axiom registrations for partial snapshot_binding. Binder\nchecks entire original/prepared _rebuild AST and prior unchanged suffix/sweep/\nDFS leaves, source hashes before/after and Lean module/root hashes. It reuses\nexisting native Counter/collection semantics; library import/implementation,\nvalid key-order/type histories, physical allocation/iteration/cost and semantic\nDFS/LNF correctness remain explicit. No new runtime layer or source/checker/\nguard/resource change. Recursive source gate pending preserved256MiB failure;\nfinite leaves cannot discharge it. No whole ledger row promotion.\n\nNext sourceUfInit_normalStorage composes actual initializer graph prefix and\nnormal rebuild, deriving its call boundary registries/pred read from original\nBEFORE live/private owner. Then perform exact whole-D3/current caller domain\nreview and continue legal fixed-vertex histories/current semantic-node layout.\nOther rejection paths and D3 all-fields/current semantic correspondence remain.\nR01/D3/snapshot_binding partial; D1/D2, accepted repair/caller, totality,\nphysical/cost and both papers incomplete. Correction prepared/unapplied, general\nrestoration false. Original/prepared sources, prior proofs and UF witness retained.\nGoal active; original completion gates preserved.\n'
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
paths=[source,f/'source_uf_rebuild_normal_binding.py',f/'UF_REBUILD_NORMAL_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['prepare-uf-normal-registration.py','lnf-uf-normal-register.py','lnf-uf-normal-register.log','validate-uf-normal.py']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,534)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: actual complete normal UF rebuild storage/six result refs; two roots registered, finite binding/evidence hashes checked. Initializer/history/domain, library realization, recursive gate and whole D3 remain open. Goal active.')
