from pathlib import Path
s=Path('/tmp/validate-uf-graph-receivers.py').read_text()
s=s.replace("a=f/'witnesses/uf_reject_graph_receivers';source=f/'LNF/Reducible/SourceUfRejectGraphReceivers.lean'","a=f/'witnesses/uf_reject_actual_receivers';sources=[f/'LNF/Reducible'/n for n in ['SourceUfRejectActualReceivers.lean','SourceUfCandidateDfsArguments.lean']]")
s=s.replace("for n in re.findall(r'^theorem (\\w+)',source.read_text(),re.M)","for source in sources for n in re.findall(r'^theorem (\\w+)',source.read_text(),re.M)").replace('len(roots)==4','len(roots)==2')
s=s.replace("assert 'import LNF.Reducible.SourceUfRejectGraphReceivers' in (f/'LNF.lean').read_text()","for source in sources:assert 'import LNF.Reducible.'+source.stem in (f/'LNF.lean').read_text()")
a=s.index("review='''");b=s.index("\n(a/'SOURCE_SCOPE_REVIEW.md')",a)
review='''# R01 turn251: shared receiver execution and actual candidate DFS arguments

Exact claim: sourceUfReject_dryEscape_actualReceiverCalls composes the selected
succ/pred frames on ONE actual ESCAPE execution. Candidate native successor
add, intermediate predecessor attribute/subscript reads and predecessor add
are exposed. The actual rejection constructor supplies shared dry/cleanup/
restore/tail states. Both graph fields are retained at final. Each conditional
discard uses its original guard, including skipped branches; available reads
are not claimed to be evaluations of skipped source expressions.

The proof uses the prior selected-field root for registered/probed/final reads,
then cases on the ACTUAL rejection run before deriving both dry-state reads
and applying sourceUfRejectCleanup_graphReceiverEvaluations. It does not choose
unrelated existential witnesses for the two field proofs. Candidate evaluation
uses the same actual edge run. No runtime constructor or source semantics layer
is added, and no desired AFTER read/frame/content/storage is supplied.

Exact original domain: maintained backend/pred registry; BEFORE native integer
successor/predecessor rows and x/y graph reads; original self.succ/self.pred
references; self private ownership token != 0 for the DFS observer frame; actual
preamble/edge/DFS/normal dry ESCAPE rejection. Both actual membership booleans
are bound by the fixed-vertex preamble theorem, not assumed false.

sourceUfInsertionPreamble_candidateDfsArguments proves self.dfs_tree, dfs_int,
dfs_revint and succ reads at inserted, the actual candidate DFS argument
entry. The three ORIGINAL DFS argument reads are extracted from the actual
capture constructor, not supplied as premises. Original native graph reads
and fixed-vertex guard binding derive registered=captured; capture and native
edge frames preserve the attribute object. This second theorem requires no
self ownership, DFS/rejection run, AFTER read, or SourceOuterMemory premise.
The only original self attribute premise is its succ receiver read.

Acceptance: both changed targets passed Lean4.35.0-rc3 on first attempt, one
compiled/362 exact cache and one compiled/363 cache. Two public roots registered.
Original/prepared/frozen source and finite exact AST leaf remain unchanged and
validate. Recursive prefix source validation remains pending the preserved
256MiB failure, not discharged by this focused hash/leaf check. No checker,
resource limit, full audit or correction application changed in this turn.

Exact next lemma: sourceUfReject_dryEscape_boundObservations, composing existing
complete snapshot/counter/completion observations with these shared receiver
and capture-derived candidate argument roots in the existing whole original
domain. Then derive BEFORE self graph receivers and scratch/forest/DSU layout
from chronological constructor/legal history; current supplied BEFORE reads
are not claimed to follow from constructors already.

Whole paper D3 still concerns actual dfs.py NON-ADOPTING insertion and NON-TREE
deletion preserving all jungle/tree, interval and reverse fields. The UF
adopting/rejected witness is retained and concerns caller rollback. These new
results address only one normal prepared caller ESCAPE path. Current legal
history/constructor reads and Jungle/clock/node layout, early rejection and
fallback/rebuild remain open. D1/D2, accepted repair/caller correctness, totality,
physical/cost and both papers remain incomplete. Correction prepared_unapplied,
general_restoration_proved=false; Goal active. Whole row statuses stay partial.
'''
s=s[:a]+'review='+repr(review)+s[b:]
s=s.replace("{source.name:hashlib.sha256(source.read_bytes()).hexdigest()}","{source.name:hashlib.sha256(source.read_bytes()).hexdigest() for source in sources}")
s=s.replace('selected graph pointer phase frames and candidate/conditional cleanup intermediate receiver evaluation reads','shared actual receiver execution and capture-derived candidate DFS arguments').replace('both fields on the same actual rejection constructor','complete snapshot/counter/completion observations with shared receiver and DFS arguments')
s=s.replace("paths=[source]+[Path('/tmp')/n for n in ['make-uf-graph-receivers.py','prepare-uf-graph-registration.py','lnf-uf-graph-register.py','lnf-uf-graph-register.log','validate-uf-graph-receivers.py','SourceUfRejectGraphReceivers-attempt1.lean','lnf-uf-graph-receivers-1.log']]","paths=sources+[Path('/tmp')/n for n in ['make-uf-actual-receivers.py','make-uf-dfs-arguments.py','prepare-uf-actual-registration.py','lnf-uf-actual-register.py','lnf-uf-actual-register.log','prepare-uf-actual-validation.py','validate-uf-actual-receivers.py']]")
s=s.replace('==[(1,361)]','==[(1,362),(1,363)]').replace('four focused roots','two focused roots')
Path('/tmp/validate-uf-actual-receivers.py').write_text(s)
