import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_sweep_return';source=f/'LNF/Reducible/SourceUfSweepReturn.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_sweep_return_binding as leaf
assert (json.dumps(leaf.products(),indent=2)+'\n').encode()==(f/'UF_SWEEP_RETURN_SOURCE_BINDING.json').read_bytes()
names=['sourceUfSweep_returnMemory','sourceUfSweep_returnTuple','sourceUfSweep_returnCallerStorage'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfSweepReturn' in (f/'LNF.lean').read_text()
review='# R01 turn267: actual UF normal return and caller storage\n\nExact claim: sourceUfSweep_returnMemory composes SAME actual successful UF\ntraversal and native return-tuple allocation, deriving original-state private\nclosure and freshness of parents/types/lp/forest/tuple. sourceUfSweep_returnTuple\nderives exact lp/loopParent/looptype reference order and actual native private\nrole. sourceUfSweep_returnCallerStorage preserves full ordinary caller DFS/graph\nstorage through SAME complete normal sweep, using the existing frame theorem.\n\nDomain: memory root takes ordinary BEFORE StorageLive and actual normal run.\nCaller root takes ordinary BEFORE CallerGraphStorage and SAME run. Tuple root\nneeds actual run alone. No desired AFTER state/storage/contents/ownership/frame/\ndomain, SourceOuterMemory, or oracle. Prior traversal models ValueError escape;\nthis return relation requires true traversal, so no fabricated exception tuple.\nExisting native object model represents immutable tuple values by array objects,\nconsistent with prior DFS return/unpack modeling. No semantic LNF-correctness,\ntermination, physical allocation or cost conclusion follows from these roots.\n\nAcceptance: focused Lean4.35.0-rc3 passed first attempt, 1 compiled/531 exact cache\nhits. Three roots registered for trusted capture/controller audit. Finite binder\nreuses exact unchanged outer leaf, checks original/prepared final return AST,\nsource hashes before/after and exact Lean source/root hashes. Recursive source\nbinding gate remains pending preserved256MiB failures; this finite leaf cannot\nclear it. No whole row promotion or source/checker/limit changes. Original source,\nprepared correction, kernel witness and existing proofs retained.\n\nNext sourceUfRebuild_sweepResultFields binds actual evaluated sweep arguments,\nSAME normal return, tuple unpack and actual receiver lp/loopParent/looptype writes.\nThen Counter/loopcounts/work/last_size/rebuilds suffix. Other rejection paths,\nchronological fixed-vertex callers/initializers, current jungle/tree/interval/\nreverse semantic-node correspondence and semantic loop correctness remain.\nD3/R01/snapshot_binding partial; D1/D2, repair/caller, totality, physical/cost and\nboth papers incomplete. Correction prepared/unapplied; general restoration false.\nGoal active, all proof gates preserved.\n'
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
paths=[source,f/'source_uf_sweep_return_binding.py',f/'UF_SWEEP_RETURN_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['prepare-uf-return-registration.py','lnf-uf-return-register.py','lnf-uf-return-register.log','validate-uf-return.py']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,531)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: actual UF normal return/private closure/caller storage; three roots registered, finite binding/evidence hashes checked. Return/rebuild, recursive gate and whole D3 remain open. Goal active.')
