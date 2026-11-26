import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/dfs_observer_attributes';m='SourceDfsObserverAttributes'
source=f/'LNF/Reducible'/f'{m}.lean';roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',source.read_text(),re.M)];assert len(roots)==4
b=json.loads((f/'DFS_OBSERVER_ATTRIBUTES_SOURCE_BINDING.json').read_text());assert b['lean_modules_sha256'][m]==hashlib.sha256(source.read_bytes()).hexdigest()
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding');assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots'];assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
review='''# R01 turn231: actual DFS attribute observer protection

Exact claim: four universal roots preserve any existing native attribute observer through maintained primitive history and all six actual DFS restore phases; mixed source history and actual caller insertion DFS additionally require an original owned observer role distinct from privateFrameRole. Allocation, dictionary/array/set mutations and copied restore use existing object-kind frames. Private-frame writes use original ownership separation and pointwise owner retention. Actual caller history is derived from the literal insertion execution and original CallerGraphStorage/Jungle/clock/graph/read domains. No unchanged AFTER or SourceOuterMemory premise is introduced.

Review caught that unrestricted arbitrary attribute protection through mixed history would be false: private string-key writes also modify attributes. The explicit BEFORE role separation is necessary; its derivation for the UF lp receiver is still an honest constructor/caller domain gap. This proof does not assert that lp already meets it. Primitive history and six-field restore require only native attribute typing, since those phases contain no attribute writes. Optional level uses the existing general receiver frame, including the absent-level branch.

Acceptance met for the finite observer-frame dependency of sourceUfDryCall_restoreDfs_forestEntry. Not yet the whole forest-entry lemma, UF helper, D3 or snapshot_binding. Next: derive lp original role/separation from construction, transport through capture/registration/add, compose actual caller observer protection with dry-call named-field, prefix and restore frames, and saved forest/link/outer input protection; bind literal lp assignment. Remaining helper order/rejection/fallback/cleanup, actual caller graph/read/self/operand/semantic-node layout, D1/D2, repair/caller, totality and physical/cost/alias gaps remain separate. Fixed-vertex edge-update paper scope unchanged; registration is an internal correction dependency.

Lean 4.35.0-rc3 checked the changed target: one compiled, 321 exact cache hits. First focused attempt exposed the old optional-level lemma's tree-only specialization; the existing general lemma resolves it. Both logs retained. Versioned binding inherits all existing source hashes, literal source/template/restore-helper guards and original correction history. No finite replay is represented as a universal proof. Original immutable UF rejection witness and prior proofs preserved; correction prepared/unapplied. Controller owns full audit after trusted Stop capture. Whole ledger statuses and Goal remain incomplete.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['make-dfs-observer.py','prepare-dfs-observer-register.py','lnf-dfs-observer-register.py','lnf-dfs-observer-register.log','validate-dfs-observer.py','lnf-dfs-observer-1.log']:
 raw=(Path('/tmp')/name).read_bytes();(a/(name+'.md')).write_bytes(raw);(a/(name+'.md.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'.md\n')
raw=source.read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw);(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3';assert r['focused_builds'][0]['compiled']==1
print('Validated four observer roots, inherited binding, exact checked source and evidence; whole scopes partial.')
