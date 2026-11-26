import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re,sys
f=Path('lnf/formal');a=f/'witnesses/uf_sweep_header';source=f/'LNF/Reducible/SourceUfSweepHeader.lean'
sys.path.insert(0,str(f.resolve()))
import source_uf_sweep_header_binding as leaf
assert (json.dumps(leaf.products(),indent=2)+'\n').encode()==(f/'UF_SWEEP_HEADER_SOURCE_BINDING.json').read_bytes()
names=['sourceUfSweep_headerRunMemory','sourceUfSweep_seedHeaderMemory'];roots=['LNF.Reducible.DfsD3.'+n for n in names]
assert re.findall(r'^theorem (\w+)',source.read_text(),re.M)==names
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:assert root in row['proof_roots'] and '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.SourceUfSweepHeader' in (f/'LNF.lean').read_text()
review='''# R01 turn265: actual UF header/type writes and work loop

Exact claim: sourceUfSweep_headerRunMemory derives private closure relative to
original state and body scratch freshness through actual header, including
comprehension find calls, SELF removal/type write, REDUCIBLE type write and
nested worklist/predecessor loops. sourceUfSweep_seedHeaderMemory immediately
composes SAME chronological actual prefix so lp/types freshness is derived,
not a supplied result. Both normal and ValueError escape paths retain old objects
and owners and live storage; newly referenced objects remain original-state fresh.

Domain: general header theorem uses BEFORE SourceOfflinePrivateMemory and original
lp/types freshness. Composed root takes only ordinary BEFORE StorageLive, actual
prefix and actual header starting at prefix endpoint. Every guard reads current
heap; native operations and finite loop transitions supply the trace. No desired
AFTER memory/frame/contents/owner/domain/unchanged-state, SourceOuterMemory, or
whole-run oracle. False verdict denotes UF raise ValueError, never a boolean
return. Semantic LNF correctness and termination are not conclusions here.

Source review: UF has extra not-zprime-in-worklist guard absent from the offline
verdict algorithm. We model exact short-circuit membership/body, prime!=head,
work membership and conditional add in UF-specific enqueue/scan/work relations.
No assumption that offline whole loop is identical or idempotence shortcut.
Find/comprehension and low-level native find/set/read primitives are reused;
actual SELF=3 and REDUCIBLE=1 native integer writes appear in order. Scratch
allocations derive body/work original-state freshness; constructor-derived private
closure ensures find mutations target private item refs. Induction on actual UF
predecessor scan/work-loop retains closure through all steps and escape.

Acceptance: focused Lean4.35.0-rc3 passed, 1 compiled/529 exact cache hits. First
attempt needed explicit empty-set allocation object; source review then added
exact UF work guard/relations. Second omitted work argument in guard applications;
third supplies it. Both failed sources/logs preserved. Two roots registered for
trusted capture/controller audit. Finite binding checks original/prepared header
statements/whole while AST, constants, exact DSU find/internal-find and DFS
BackEdge/Ancestor/range_subsetof helpers, source hashes before/after, and explicit
unmodeled outer skip/union/result ASTs. Recursive prefix gate remains pending
preserved256MiB failures; finite leaf cannot clear it. No runtime, checker, guard,
resource change or whole row promotion. Live metadata typo names actual previous
SourceUfSweepSeedDsuPrefixRun; immutable prior evidence remains unchanged.

Next sourceUfSweep_outerRunMemory binds loopParent[z]=w followed by ordered union
on actual body enumeration, reverse-index traversal/skip, then composes prefix and
header closures on SAME run. Outer/result tuple, rebuild receiver field writes/
counters, chronological initializer/fixed-vertex callers and other rejection paths
remain. Whole D3 still needs all jungle/tree/interval/reverse fields and current
semantic-node correspondence. R01/snapshot_binding partial; semantic loop correctness,
D1/D2, repair/caller, totality and physical/cost separate; both papers incomplete.
Correction prepared/unapplied, general restoration false; Goal active. Prior proofs,
frozen sources and audited witness retained.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
paths=[source,f/'source_uf_sweep_header_binding.py',f/'UF_SWEEP_HEADER_SOURCE_BINDING.json']+[Path('/tmp')/n for n in ['fix-uf-sweep-header.py','prepare-uf-header-registration.py','lnf-uf-header-register.py','lnf-uf-header-register.log','validate-uf-header.py','SourceUfSweepHeader.failed1.lean','lnf-uf-sweep-header-1.log','SourceUfSweepHeader.failed2.lean','lnf-uf-sweep-header-2.log']]
for p in paths:
 name=p.name+'.md';data=p.read_bytes();(a/name).write_bytes(data);(a/(name+'.sha256.md')).write_text(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
name='SOURCE_SCOPE_REVIEW.md';(a/(name+'.sha256.md')).write_text(hashlib.sha256((a/name).read_bytes()).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 sha,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==sha
r=json.loads((a/'FOCUSED_RESULTS.json').read_text());assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,529)]
assert not r['whole_scopes_closed'] and r['recursive_source_binding_validation']=='pending_resource_failure'
assert len((f/'PROGRESS.md').read_text().split())<400
print('PASS: actual UF header/type writes, exact enqueue guard, general work-loop private closure and prefix composition; two roots registered; finite binding/evidence hashes checked. Outer/results, recursive gate and whole D3 remain open. Goal active.')
