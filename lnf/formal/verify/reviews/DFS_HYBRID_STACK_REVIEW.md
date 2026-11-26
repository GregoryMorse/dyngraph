# D3 first graph path derived from the literal hybrid stack

Exact claim: `red:inline:dfs_d3`, still partial. Previous goal turn was
verified progress: trusted Stop `20261007T233455Z-23569993f5f4` passed
680 sources / 5,816 roots. Preservation comparison commit for this batch:
`9525ca8c193f228122da305fedc00a6dfe9e1e96`.

## Finite acceptance and discharged dependency

The missing control dependency was a caller-supplied `FirstGraphPathRun`.
This batch derives it from the literal hybrid's reachable private stack
records and earlier visited state in the source data-role prefix semantics.
No correct path, visited prefix, final adoption, desired jungle or unchanged
result is an input. The current tree's ordinary child/parent consistency is an
input; its concrete owned-heap representation is explicitly not newly proved.

Acceptance for this finite dependency: exact complete hybrid AST binding,
universal prefix-step and whole-prefix invariants, extracted first-graph path
and earlier visits, then the unchanged audit/checkpoint. Focused final target
`LNF.Reducible.SourceDfsHybridFirstGraph` exited 0 under Lean 4.35.0-rc3,
compiler `470d5ce1400764999581fd26d5d72b00d990b0f4`.

| Module | Public roots | Exact finite result |
| --- | ---: | --- |
| SourceDfsHybridPrefix | 20 | Literal private records, time/reverse effects, enter/finish/skip/push transitions and initial invariant |
| SourceDfsHybridPrefixInvariant | 6 | Every source prefix step preserves derived stack ancestry, snapshots, false guards and visited nodes |
| SourceDfsHybridFirstGraph | 4 | Extracted path concludes first node y and earlier visited x; both are visited after entry |

All 30 roots and three imports are appended to the existing audit/import
files. Prior proof bytes, roots, counterexamples and physical flags remain.

## Literal effects and derived invariants

The Lean stack head is Python `stack[-1]`; lower frames occur in reverse
Python stack order. An uninitialized `children=None` is distinct from an
initialized empty list. The private frame stores exactly node, children,
index and graph flag. Visited-list membership represents the Python set's
membership, without asserting set iteration order, storage or physical cost.

Entry marks visited before the ancestor guard, performs the actual conditional
entry/reverse timestamp assignments and increments, records a false guard,
then copies current Tree children. Finish performs the actual conditional
exit/reverse assignments and increment, then pops and continues. Child selection
reads the old index and increments the SAME parent frame before either branch.
Both the literal overlap-and-not-visited push and its skip complement are kept.
Every push creates the actual-shaped pending child frame. The window is fixed
through this prefix; its graph-phase max update is outside the prefix.

Each reachable prefix state is proved to have a stack path through current
child/parent relations, exact captured child lists, false ancestor guards on
all initialized frames, their earlier visited membership and initialized lower
frames. These are conclusions of step induction from the actual-shaped initial
one-frame/empty-visited state, not caller certificates. Pop and skipped children
are covered; no desired successful traversal is assumed.

At the first true ancestor guard, fold the actual lower stack back toward its
root using those derived guards and child-parent relations. This constructs
`FirstGraphPathRun` and proves that every earlier path node is already visited.
The previously proved parent-walk lemma then forces the endpoint to y and x to
be an earlier path node. Literal entry marks y; both x and y remain visited.

## Exact source binding and limits

`source_dfs_hybrid_prefix_binding.py --check` passed against the COMPLETE active
`insHybridDFS` AST, including the graph branch reserved for the next proof.
It retains initial frame fields, last-frame read, None test, visited-before-guard
order, timestamp/reverse assignments, child copies, index advance, finish/pop/
continue, both filtering branches and fresh pending-frame pushes. The exact
template, AST hash, lines and clause boundaries are in
`DFS_HYBRID_PREFIX_SOURCE_BINDING.json`. Sources remain:

- `dfs.py`: `46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c`
- `graph.py`: `d619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd`

This is a sequential source data-role/control proof, not a complete shared-heap
interpreter or physical private-record/GC/refcount/ABI claim. Concrete Tree
children, timestamp arrays, reverse/level dictionaries and fresh private frame/
snapshot storage must still be coupled so that the current tree view remains
valid through the actual heap writes. In particular do not simply assume
disjoint child/interval buffers or a correct after-state. Bind the ordinary
source allocation/storage invariant and derive its preservation. The earlier
return-branch proofs already frame all compatible aliases with no separation.

## Exact residuals and next finite job

Whole D3 is partial. Next couple current owned Tree child/interval/level and
private stack roles to the existing SAME initial Tree write heaps and the
literal timestamp steps; bind actual LCA heap seek. Then use derived earlier
visited x/y to exclude a graph-search x frame and preserve the target parent
and incoming lists through actual clear/adopt calls. Integrate complete normal
suffix adoption with the proved early-return field frames before promoting D3.

No full mutable graph phase, final configuration, normal termination, exception
rollback, caller snapshot restoration, constructor/history or physical runtime
claim is newly proved. These retain their exact separate scopes. No physical
allocator/ABI/GC/GIL/compiler extension was added. Both papers incomplete;
persistent Goal active, reducible first. Full audit and checkpoint follow,
with all 187 queue rows refreshed from the audited ledger.


Full original audit observed terminal exit 0 at 2026-10-08T00:06:05.936597+00:00:
**683 sources / 5,846 roots**, exact Lean 4.35.0-rc3. All 30 new roots use
accepted logical axioms. Preservation validation passed: all prior Lean bytes,
root axiom sets and 35 protected inputs unchanged,
including all three earlier D3 source-binding scripts/manifests, original
checker/resource controls, manuscripts, counterexamples and physical flags /
retractions. Only D3 appends roots and precise remaining clauses. Its whole
scope remains partial; counts and both false paper flags remain honest.
All 187 queue rows refreshed from audited ledger. Goal active. NEXT: concrete
source heap/storage coupling of current Tree child/interval/level/private roles
and actual LCA heap seek, then visited-derived graph-search-x exclusion and
actual clear/adopt target/incoming-list preservation. Immutable checkpoint follows.


Immutable checkpoint observed after request terminal exit 0 and actual local
result.json read: `20261008T000758Z-799a0a82ede3`, commit `799a0a82ede3e0ff27703dd0b5eaa0c4b8bd9a15`,
checked 2026-10-08T00:08:07.757077+00:00; **683 sources / 5,846 roots**, exact Lean
4.35.0-rc3. Sources atomically committed; all original checker constraints passed.
Claims SHA-256: 00d824cb7f316746b027750282356dfa04b4510483e28c8ec2259897f526f48b.
Bundle SHA-256: 0c9e04f9664b51125276ab6e7df31add5f26fb683ffee1c42d06580eeae79e00.
Artifacts SHA-256: 3ef864b682e1c59d65a974d5cb0970d089d5267e1f8d4e1554c6cca79732abf6.
D3 remains partial. The active first-graph path and earlier visited x now come
from reachable source data-role stack states; concrete heap/storage coupling,
actual LCA heap seek and later clear/adopt target/incoming-list preservation
remain required. NEXT: bind ordinary owned child/interval/level/private roles
through actual initial Tree and timestamp writes, then derive graph-search-x
exclusion and target preservation using the derived visits. No caller path,
visited or desired after-state certificate may replace that work. Both papers
incomplete; Goal active, reducible first. All prior proofs/counterexamples and
original controls preserved. Queue refreshed from audited ledger and checkpoint;
trusted Stop captures final documentation before the next Goal turn.
