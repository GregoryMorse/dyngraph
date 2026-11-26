import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/caller_seed_insertion_bridge'
b=json.loads((f/'CALLER_SEED_INSERTION_BRIDGE_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_REGISTRATION_JUNGLE_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
modules=['SourceCallerSeedInsertionEnvironment','SourceCallerSeedInsertionRollback']
roots=['LNF.Reducible.DfsD3.'+n for m in modules for n in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert b['proof_roots']==roots and len(roots)==3
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3');assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
for m in modules:assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
review='''# R01 turn211: actual paired insertion, snapshot and rejection rollback

Exact finite claim: actual root1 construction and guarded registration with injective virtual0/root1 semantic labels and exact fixed vertex coverage, followed by paired seed edges, supplies the live Jungle, graph, addresses and native snapshot payload. These are outputs of the bridge. SourceOuterMemory, desired AFTER equality and unchanged guards/frames are not premises.

sourceRedSeqStateRegistration_seedInsertion_callerEnvironment transports the current graph and literal call environment through actual paired add and actual snapshot capture. It binds all17 outer reads to the structural registered-star Jungle and composes snapshot/literal frames. Native produced parent[target] != source implies all original objects, all treeFields attributes and all typed original-object subscript observations remain unchanged, including intervals and reverse intervals.

sourceCallerGraphInputReads_absentEdge derives BOTH native absence tests from ordinary BEFORE semantic absence using the actual graph input, paired dictionaries and reciprocal set domain. No assumed post-insertion set content or rollback equality is used.

sourceRedSeqStateRegistration_seedInsertion_rollbackData constructs six native snapshot reads, exact row key domains and semantic scope from actual construction/registration/seeding. For an actual next paired add and failed-probe rollback carrying that saved payload, it derives current caller memory, all six saved payload reads, unchanged tree attributes and LNF state, unchanged graph dictionary objects, exact restored child/interval key domains and valid restored references containing the saved row values. Originally owned graph set memberships are restored when the pair was absent BEFORE. Row addresses themselves can change and are not asserted unchanged. This is a quantified kernel proof, not finite replay evidence.

Acceptance met for these three roots. Two changed targets passed first checks under Lean4.35.0-rc3, one compile each and 457/458 exact cache hits. Unused copied control parameters are harmless compiler warnings. No proof/source/resource guard changed.

Whole statement/domain review: paired seed stages are graph mutation stages, not a proof of arbitrary accepted full caller histories; registered-star structural Jungle does not assert Configuration DFS-validity for an arbitrary seed graph. Complete rejected caller endpoint cleanup and binding its existential saved payload to the constructed row invariant remain next. Use sourceRedSeqInsertionRun_existingRejectedOriginalData with BEFORE semantic endpoint incidence, deriving its native premises from actual seed reads. Then review exact whole D3 scope before further layers. D3 and snapshot_binding remain partial; D1/D2, mixed accepted histories, repair/caller correctness, totality, physical/cost, sorted rebuild, the prepared/unapplied UF correction and both papers remain open. Goal remains active.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for src,dest in [('/tmp/lnf-insertion-bridge-register.log','REGISTRATION.log.md')]:
    raw=Path(src).read_bytes();(a/dest).write_bytes(raw);(a/(dest+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+dest+'\n')
for n in ['make-seed-insertion-env.py','make-seed-rollback.py','prepare-insertion-bridge-register.py','lnf-insertion-bridge-register.py','validate-insertion-bridge.py']:
    raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw);(a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
results=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert results['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert len(results['focused_builds'])==2
print('Three roots, frozen source chain, focused logs and exact residual scope validated; whole scopes partial.')
