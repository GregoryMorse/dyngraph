import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/uf_dry_reject_whole_helper'
modules=['SourceUfDryRejectWholeHelper']
roots=['LNF.Reducible.DfsD3.'+name for m in modules for name in re.findall(r'^theorem (\w+)',(f/'LNF/Reducible'/f'{m}.lean').read_text(),re.M)]
assert roots==['LNF.Reducible.DfsD3.sourceUfDryReject_restoreHelper_observations']
b=json.loads((f/'UF_DRY_REJECT_WHOLE_HELPER_SOURCE_BINDING.json').read_text())
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots'];assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
for m in modules:
 assert 'import LNF.Reducible.'+m in (f/'LNF.lean').read_text()
 assert b['lean_modules_sha256'][m]==hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()
review='''# R01 turn240: complete prepared helper after actual reject cleanup

Exact claim: sourceUfDryReject_restoreHelper_observations composes the whole
normal prepared restore helper after the actual paired conditional native graph
discards. At FINAL helper state it derives all three self DFS references; original
loopParent/looptype/loopcounts dictionary/array values and self references;
work/last_size; all six DFS observations (child dictionary and all original rows,
predecessor, roots, enabled level, interval dictionary and all original rows,
reverse dictionary); the original forest dictionary and self.lp reference; and
parent/rank observations of every original forest item. This closes the earlier
forest/link and loop suffix gaps for the normal helper in this exact domain.

Proof: reuse the previously passed native phase arguments. Private selected-row
composition lemmas adapt those same statements to actual cleanup entry; the
public wrapper derives both row selections and complete key coverage. Ghost
normalization changes only the unused ghost values, retaining actual heaps,
keys, receivers, references, native writes and phase order. Native original
dictionary-list absence/key-completeness clauses derive key coverage, rather
than supplying it. Literal outer/inner tuple unpacks derive all phase locals;
actual capture/caller/dry/cleanup/prefix/child-slice attribute frames bind the
post-slice child receiver. Cleanup non-set attribute framing separately carries
lp.djs_forest and tree named-field reads across the ACTUAL cleaned heap. Every
reference in those clean-field statements is explicit in the passing version.

The actual child/interleave/interval/reverse runs derive private saved-memory
frames, owners and tree registry. These protect saved forest/link/outer tuple
inputs and yield actual forest receiver and saved entries. Native forest/link
restore results give original forest and item parent/rank; array/dictionary and
named-field frames retain all six DFS observations through that suffix. Saved
loop parent/type/count values and captured outer identity are protected through
the actual forest suffix. Native loop dictionary/array restore and self pointer
assignments derive original loop/scheduler state. Native dictionary consistency
and original roles handle possible aliases, with no desired final-state premise.
The actual loop suffix retains the six DFS and forest/link observations; native
attribute frames retain the three self DFS references.

Exact domain: prepared unapplied correction, fixed-vertex paper scope with empty
newly_added loop, finite NORMAL native runs, independent recorded had_succ and
had_pred booleans. Ordinary BEFORE maintained graph/DFS storage, original loop
and self roles/exclusions, lp attributes/role71 distinct from self, forest role72,
native original payload/item typing and complete original forest key coverage.
Actual capture, registration, paired graph add, incremental DFS, dry call, paired
conditional graph cleanup and complete helper run. No supplied child/interval
row-selection or key-coverage premises, AFTER storage/content or desired-read
certificate, unchanged probe/cleanup state or SourceOuterMemory. Forest coverage
remains explicit BEFORE scope and is not claimed derived from legal history.

This is normal helper restoration, not a totality theorem or a proof of every
concrete UF rejection branch. The theorem does not yet bind the recorded guard
booleans to the insertion preamble, prove fixed-vertex newly_added emptiness,
or assert restored graph values/rejected_ops/return/raise behavior. No whole
ledger row is promoted. The original kernel-refuted UF claim and its audited
witness remain unchanged, and the source correction remains prepared/unapplied;
CORRECTIONS general_restoration_proved is not advanced by this scoped theorem.

Next exact lemma/tactic: sourceUfReject_fixedVertex_guardBinding. Evaluate actual
preamble native membership under fixed original endpoint membership; derive
newly_added=[] and had_succ/had_pred. Compose literal reject graph cleanup and
the passed complete helper, then bind the counter and return/raise order. Derive
graph rollback from actual add/discard semantics with the original recorded
membership, not from an unchanged AFTER premise. Bind original forest coverage
and DSU role71/entry to legal history. Chronological Jungle/graph/read/self/
operand/semantic-node layout, all rejection/fallback/rebuild paths, D1/D2,
repair/caller, totality and physical/cost remain open. R01, D3, snapshot_binding
and both papers incomplete; Goal active.

Validation: Lean4.35.0-rc3 passing focused build 1 compiled/348 exact cache hits.
First attempt failed only on four unresolved right-hand values in cleanup
attribute-field statements; generator and failed log retained. Those values are
explicit in the passing source. Harmless unused private proof-variable warnings
retained. Source-binding extension inherits every prior frozen/prepared source
and exact registration/reject/dry-call/helper AST guard. No original source,
proof/checker/resource guard, completion gate or correction changed. No full
manual audit or unchanged target recheck. Trusted capture and controller audit
remain external; this batch is focused-pass WIP until audited.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['make-uf-reject-whole-helper-attempt1.py','make-uf-reject-whole-helper.py','prepare-uf-reject-whole-register.py','lnf-uf-reject-whole-register.py','lnf-uf-reject-whole-register.log','validate-uf-reject-whole.py','lnf-uf-reject-whole-helper-1.log']:
 raw=(Path('/tmp')/name).read_bytes();name+='.md';(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for m in modules:
 raw=(f/'LNF/Reducible'/f'{m}.lean').read_bytes();name='CHECKED_'+m+'.lean.md';(a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,348)]
assert not r['whole_scopes_closed']
print('Validated complete UF normal helper restoration after actual rejection cleanup; concrete caller/graph/guards and whole scopes partial.')
