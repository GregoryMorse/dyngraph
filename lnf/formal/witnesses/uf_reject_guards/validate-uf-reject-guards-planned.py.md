import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import hashlib,json,re
f=Path('lnf/formal');a=f/'witnesses/uf_reject_guards'
module='SourceUfRejectGuardBinding'
source=f/'LNF/Reducible'/f'{module}.lean'
roots=['LNF.Reducible.DfsD3.'+n for n in re.findall(r'^theorem (\w+)',source.read_text(),re.M)]
assert roots==['LNF.Reducible.DfsD3.sourceUfReject_fixedVertex_guardBinding','LNF.Reducible.DfsD3.sourceUfReject_nativeRowRollback']
b=json.loads((f/'UF_REJECT_GUARDS_SOURCE_BINDING.json').read_text())
assert b['proof_roots']==roots
assert b['predecessor_check_mode']=='unchanged CLI, no --write, inherited process limits, before/after bytes equal'
assert b['preceding_checker_sha256']==hashlib.sha256((f/'source_uf_dry_reject_whole_helper_binding.py').read_bytes()).hexdigest()
assert b['lean_modules_sha256'][module]==hashlib.sha256(source.read_bytes()).hexdigest()
assert not b['whole_D3_closed'] and not b['whole_snapshot_binding_closed']
row=next(r for r in json.loads((f/'claims.json').read_text())['claims'] if r['id']=='red:inline:snapshot_binding')
assert row['status']!='verified'
for root in roots:
 assert root in row['proof_roots']
 assert '#print axioms '+root in (f/'LNF/Audit.lean').read_text()
assert 'import LNF.Reducible.'+module in (f/'LNF.lean').read_text()
review='''# R01 turn241: fixed-vertex preamble and native graph-row rollback

Exact claim and scope: sourceUfReject_fixedVertex_guardBinding derives
newly_added=[] and registered=captured after an actual prepared insertion
snapshot and normal registration run, and binds recorded had_succ/had_pred to
original successor/predecessor integer memberships. Before premises are typed
successor/predecessor dictionaries, existing successor x/y reads, predecessor
y read, and native integer successor x / predecessor y set rows. Receivers are
explicit succ/pred parameters. This is fixed-vertex edge-update scope, allowing
x=y and either original edge membership; no new-node lifecycle claim is made.

sourceUfEdgeWasPresent evaluates native dictionary-key membership, short circuits
false when absent, and otherwise reads the selected native set membership.
SourceUfInsertionPreambleRun sequences actual capture, those pure membership
reads, and actual SourceUfCallerRegistrationRun. No recorded flag is defined
by a desired restoration result. The capture's existing-object frame preserves
original dictionary and set reads; original endpoint presence then reduces the
actual deduplicated newly_added list to empty. Case analysis on the real empty
registration loop proves identity. Native guard evaluation yields both recorded
flags. No desired AFTER storage/content/read or SourceOuterMemory is supplied.
Self.succ/self.pred receiver binding to these parameters is explicitly residual.

sourceUfReject_nativeRowRollback proves a finite necessary graph-rollback step:
actual native add and then conditional native discard restore every integer
membership and row uniqueness. When originally present, the cleanup branch
skips (its native transition is final=added); otherwise an actual discard runs.
The proof uses native membership theorems, native object/list injection, and
original membership to cancel insertion/deletion. Native set enumeration may
change; neither heap/list identity nor physical bit-for-bit equality is claimed.
This normal branch relation is not a restored-state premise. No assumption
final=before occurs. It does not presume preservation across DFS/dry calls.

Acceptance met: native fixed-vertex preamble/registration guards are derived
chronologically through snapshot capture, and conditional add/discard cancels
membership for EVERY integer. These close finite parts of R01 snapshot binding.
They do not compose full graph rollback through intervening DFS/dry/helper
execution, concrete rejection dispatch, counter increment or return/raise.
The passed complete helper observations remain reusable, unmodified.

Exact next lemma/tactic: sourceUfReject_graphRows_afterDry. Use original graph
registry ownership and actual incremental DFS/dry native frames to derive graph
dictionary references and row contents at cleanup entry. Compose paired add and
recorded-flag cleanup using sourceUfReject_nativeRowRollback; quantify all rows
and distinguish cross-row alias cases using maintained graph registries. Then
bind full cleanup/helper/counter/return order and rejection dispatch. Original
forest-key coverage, DSU role71/entry and self.succ/self.pred must be derived
from legal history; chronological Jungle/graph/read/self/operand/semantic-node
layout remains open. Full rejection/fallback/rebuild, D1/D2, repair/caller,
totality and physical/cost gaps remain separate. No whole ledger row is promoted.
Original UF witness and all prior proofs are retained, correction remains
prepared/unapplied, and general_restoration_proved is not advanced here.

Verification: pinned Lean4.35.0-rc3, one changed module compiled and 349 exact
cache hits. Attempt1 errors concerned omitted implicit guard values and pinned
core list/object injection names; corrected source passed attempt2 without
warnings. Failed log/generator retained. New versioned binding inherits every
preceding frozen/prepared source, literal registration/reject/helper AST guard.
Python import recursion initially failed before source checks; further recursive
attempts hit the unchanged 256 MiB cap while parsing ancestors. The final new
binding invokes the UNCHANGED preceding binding CLI in a short-lived child,
without --write, inheriting the same 256 MiB limit and existing cgroup. It
requires identical preceding product and checker bytes before/after; the prior
CLI executes every original recursive products/equality/source/template guard.
The new product inherits its guarded fields and adds this module's hash/roots
and exact scoped review. This modular invocation reduces retained caller stack;
no prior checker, proof/resource limit, source or semantic guard is modified.
Registrar preserves failed log. Audit/checkpoint remains controller-owned;
focused-pass WIP is not independently full-audited until the controller says so.
Goal and both papers remain active/incomplete.
'''
(a/'SOURCE_SCOPE_REVIEW.md').write_text(review)
for name in ['make-uf-reject-guards-attempt1.py','make-uf-reject-guards.py','prepare-uf-reject-guards-register.py','lnf-uf-reject-guards-register.py','lnf-uf-reject-guards-register.log','lnf-uf-reject-guards-register-attempt1.log','lnf-uf-reject-guards-register-attempt2.log','lnf-uf-reject-guards-register-attempt3.log','lnf-uf-reject-guards-register-recursive.py','uf-reject-guards-binding-template.py','validate-uf-reject-guards.py','lnf-uf-reject-guards-1.log']:
 raw=(Path('/tmp')/name).read_bytes(); name+='.md'; (a/name).write_bytes(raw)
 (a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
raw=source.read_bytes();name='CHECKED_'+module+'.lean.md';(a/name).write_bytes(raw)
(a/(name+'.sha256.md')).write_text(hashlib.sha256(raw).hexdigest()+'  '+name+'\n')
for p in a.glob('*.sha256.md'):
 digest,name=p.read_text().split();assert hashlib.sha256((a/name).read_bytes()).hexdigest()==digest
assert len((f/'PROGRESS.md').read_text().split())<400
r=json.loads((a/'FOCUSED_RESULTS.json').read_text())
assert r['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert [(x['compiled'],x['exact_cache_hits']) for x in r['focused_builds']]==[(1,349)]
assert not r['whole_scopes_closed']
print('Validated fixed-vertex preamble and extensional native row rollback; chronological graph/caller and whole scopes partial.')
