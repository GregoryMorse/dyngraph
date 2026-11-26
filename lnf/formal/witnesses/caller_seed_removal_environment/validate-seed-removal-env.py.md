import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import json,hashlib,shutil
f=Path('lnf/formal');a=f/'witnesses/caller_seed_removal_environment'
b=json.loads((f/'CALLER_SEED_REMOVAL_ENVIRONMENT_SOURCE_BINDING.json').read_text())
for m,h in b['lean_modules_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
for n,h in b['checked_predecessors_sha256'].items():assert hashlib.sha256((f/n).read_bytes()).hexdigest()==h,n
prior=json.loads((f/'CALLER_SEED_NON_TREE_FIELDS_SOURCE_BINDING.json').read_text())
for k in prior:
    if k.startswith('literal_'):assert b[k]==prior[k],k
roots=['LNF.Reducible.DfsD3.sourceCallerEdgeRun_outerCallEnvironment','LNF.Reducible.DfsD3.sourceRedSeqStateRegistration_seedRemoval_deletionEnvironment']
assert b['proof_roots']==roots
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:dfs_d3')
assert row['status']!='verified'
for r in roots:assert r in row['proof_roots'] and '#print axioms '+r in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceCallerSeedRemovalEnvironment' in (f/'LNF.lean').read_text()
assert len((f/'PROGRESS.md').read_text().split())<400
for n in ['lnf-removal-env-register.log']:
    raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw)
    (a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
for p in a.glob('*.sha256.md'):
    digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
review='''# R01 turn205: chronological removed-heap binding and whole deletion/binder frames

Exact claim/acceptance: sourceCallerEdgeRun_outerCallEnvironment derives SAME literal caller environment after any actual paired edge update, using live caller tuple operands before and after the update. sourceRedSeqStateRegistration_seedRemoval_deletionEnvironment composes actual constructor, guarded registration and paired graph seed stages with actual paired removal; reevaluates d[0],d[1],d[2] at the removed heap; binds pred to actual caller.predecessors; derives current outer memory and exact remaining graph edges; then composes actual whole DFS deletion and LNF binder frames. Joint caller memory, owned tree and clock payloads survive the binder and graph payloads survive its callback. No desired AFTER reads/memory, SourceOuterMemory premise, unchanged-state or Jungle correctness premise.

Domain: root1 actual construction, actual guarded registration including repeats, injective Option-V labels virtual0/root1, exact real-vertex coverage/scope, paired graph seed stages and paired removal, both endpoints real. Main binder theorem V:Type matches existing binder semantics. Registration star parent yields the native non-tree inequality. The actual whole DFS or binder execution is required. Startup controls and future addresses are parameters. Fixed semantic vertex scope remains the intended paper branch.

Whole D3 review: This closes the chronological tuple/pred gap left by turn204 and the complete DFS call plus LNF binder field frames on the constructed branch. The full returned-true caller additionally performs root-protected cleanup: removing a now-isolated node can alter tree/interval fields, so that branch requires retained endpoint incidence or the existing rooted Configuration reasoning. No such cleanup premise is hidden in this theorem. Paired graph-add seed stages are not full accepted DFS/LNF insertions. The registration star is not claimed to be a valid DFS Jungle for arbitrary seed edges. Insertion non-adoption still needs BEFORE Jungle parent/pre/post correspondence; accepted mixed histories and semantic correctness remain open. Snapshot binding next, then D1/D2, repair/caller correctness; totality, physical/cost, sorted rebuild and prepared/unapplied UF correction remain separate. Original source editions/counterexamples/proofs/guards preserved. No whole paper ledger status promoted; full Goal active.

Verification: Lean4.35.0-rc3 passed first focused check, one changed module compiled and 452 exact cache hits. Immutable source capture/full audit belong to the trusted controller outside this turn.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for n in ['make-seed-removal-env.py','prepare-removal-env-register.py','lnf-removal-env-register.py','prepare-removal-env-validation.py','validate-seed-removal-env.py']:
    raw=(Path('/tmp')/n).read_bytes();(a/(n+'.md')).write_bytes(raw)
    (a/(n+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+n+'.md\n')
print('Binding/module/predecessor/log/root/scope validation passed; whole scopes partial; Goal active.')
