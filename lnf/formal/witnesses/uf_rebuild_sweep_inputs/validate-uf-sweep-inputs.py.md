import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_rebuild_sweep_inputs';source=f/'LNF/Reducible/SourceUfRebuildSweepInputs.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_sweep_inputs_binding as leaf
raw=(json.dumps(leaf.products(),indent=2)+'\n').encode()
assert raw==(f/'UF_SWEEP_INPUTS_SOURCE_BINDING.json').read_bytes()
names=['sourceUfRebuild_sweepInputs','sourceUfRebuild_sweepArguments_exact'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfRebuildSweepInputs' in (f/'LNF.lean').read_text()
review='''# R01 turn259: actual UF sweep argument readiness and exactness

Exact claim: sourceUfRebuild_sweepInputs derives MaintainedBackendStorage,
predecessor GraphCellRegistry, private caller ownership and exact native
argument evaluation at the second _rebuild statement. sourceUfRebuild_sweepArguments_exact
identifies each actually evaluated local argument with the derived references.

Domain: ordinary BEFORE liveness, successor/predecessor registries, private
caller ownership (any token), self.pred native read and SAME actual
SourceUfRebuildDfsRun. No desired AFTER read/frame/storage/ownership or
SourceOuterMemory premise. No assumed sweep correctness/results. The exactness
root additionally takes only actual readonly native argument evaluation.
Graph dictionary/set aliases remain allowed. Fixed-vertex update scope unchanged.

Proof: reuse passed storage/ownership, predecessor registry, DFS result fields
and caller input frame for SAME actual run. Preserved predecessor field and
three actual DFS result references reduce four left-to-right attribute reads
into the actual argument tuple. Option/product injectivity identifies every
local argument. Native evaluator does not mutate heap, allocate, call the
sweep or synthesize its result. This proves call readiness only.

Source scope: new finite leaf reuses unchanged existing rebuild leaf and
checks the actual second statement (including call name, all four argument
orders and LHS result names) in original and prepared sources. It checks
original/prepared sweep AST equality and records its hash, without claiming
the body modeled/proved. Frozen native evaluator text matches those ordered
reads; module and complete source hashes retained and checked before/after.
Old binding products remain unchanged; new product is separately versioned.

Acceptance: Lean4.35.0-rc3 focused target passes, 1 compiled/523 exact cache
hits. First attempt left native Option bind reductions; second adds rfl to
finish the definitional reductions. Failed source/log archived. Two public
roots registered for controller audit. Finite leaf validation under256MiB
passes; recursive source gate remains pending preserved256MiB failures.
No full audit, runtime correction, checker/limit change or whole-row promotion.

Next sourceUfSweep_parentTypeSeed must derive actual loopParent/looptype
comprehensions and zero-key overrides from actual predecessor order, using
native fresh allocation/write. DSU construction, sweep loop/result assignments,
rebuild counter suffix and initializer ownership/chronological history remain.
Actual D3 non-adopting insertion/non-tree deletion still needs every jungle/tree,
interval/reverse field and current semantic-node correspondence. R01 and
snapshot_binding partial. D1/D2, accepted repair/caller, totality, physical/cost
and both papers incomplete. Goal active; correction prepared_unapplied,
general_restoration_proved=false. Prior roots/witnesses/guards preserved.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for p in [source,f/'source_uf_sweep_inputs_binding.py',f/'UF_SWEEP_INPUTS_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['prepare-uf-sweep-inputs-registration.py','lnf-uf-sweep-inputs-register.py','lnf-uf-sweep-inputs-register.log','validate-uf-sweep-inputs.py','SourceUfRebuildSweepInputs-attempt1.lean','lnf-uf-rebuild-sweep-inputs-1.log']]:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,523)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: actual UF sweep arguments, two registered Lean roots, exact domains/evidence hashes and finite binding. Sweep execution, whole D3 and recursive binding remain open; Goal active.')
