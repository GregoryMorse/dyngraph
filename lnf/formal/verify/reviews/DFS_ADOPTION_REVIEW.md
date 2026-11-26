# D3 adoption: actual parent helpers and first graph-search path

Exact claim: `red:inline:dfs_d3`, still partial. Previous goal turn was
verified progress: trusted Stop checkpoint `20261007T223805Z-246af9f9e310`
passed 672 sources / 5,735 roots. This batch's local comparison commit is
`9aa4d3f8dca437a9f1ab35516d2b7e7bd46f457b`.

## Finite acceptance and discharged dependencies

The immediate missing clause is adoption versus early return. This batch
discharges the necessary parent-helper and first graph-path pieces: bind the
actual helper argument direction and normal dictionary reads; derive the
LCA seek's ancestor fact; derive the initial false hybrid guard from ordinary
old Jungle intervals; and prove where a first graph-search active path ends.
No correct LCA answer, desired final adoption or unchanged result is an input.
Both directions of the heap/parent-run refinement are proved. The final focused
target `LNF.Reducible.SourceDfsFirstGraphPath` exited 0 under exact Lean
4.35.0-rc3, compiler commit `470d5ce1400764999581fd26d5d72b00d990b0f4`.

| Module | Audited roots | Exact finite result |
| --- | ---: | --- |
| SourceDfsTreeWalk | 21 | Literal parent walk, LCA collect/seek relations, derived ancestor/rank facts and false initial hybrid guard |
| SourceDfsTreeHeapWalk | 10 | Actual attribute/dictionary reads refine the parent walk in both directions; ordinary heap constructs its run |
| SourceDfsFirstGraphPath | 3 | Recorded false guards and direct child-parent reads force first graph endpoint y and earlier active-path x |

All 34 roots and three imports are appended to the existing registration
files. Earlier Lean sources, proofs, counterexamples and axiom sets are kept.

## Exact source semantics

`graph.Tree.isAncestor(x,y)` walks parents from **x**, searching for **y**.
Its use `isAncestor(u,t)` in the insertion hybrid tests whether t is an
ancestor of u. It is different in argument direction from the interval helper
`dfs.do_isAncestor(x,y)`. Treating the Tree helper as the latter would give
the wrong graph-search control. Source inspection resolved that issue; the
earlier optional probe produced no execution evidence and is not a counterexample.

Python's terminal None is represented by the OUTER option in the source walk;
the virtual-root node is an ordinary integer-labeled node. When the node type
is `Option V`, the virtual root is the INNER `none`. They are not conflated.
`TreeParentMemory` binds the current Tree `pred` attribute and each literal
dictionary read to injective integer labels. `HeapTreeAncestorRun` records
the None test, equality test, actual attribute read and actual subscript read.
The two refinement theorems rule out inconsistent successful answers.

The literal LCA source first collects the target's parent path and then seeks
along x's parents until membership or the virtual root. The seek run itself
derives that its returned node is an ancestor of x; the theorem does not need
an assumed correct nearest-common-ancestor result. Normal whole LCA construction
and complete heap binding of its collection/seek are still separate clauses.

The computed parent map updates only y to x. Since `exit(x) < entry(y)`, the
old preorder is still strictly increasing on every computed parent edge, so
normal parent walks terminate by that old event rank. Combining the actual
seek's ancestor fact with this rank excludes y as an ancestor of the returned
LCA node after attachment, and constructs the initial false hybrid guard.
The actual heap after the literal initial remove/add has not been supplied
as a desired-state certificate or newly proved as a whole source step.

The active-path lemma uses the recorded false source parent-walk guards and
selected child's parent read. With `parent(y)=x`, a first true guard on that
path can only occur at y, and x is already a proper earlier path node. The
literal stack must still be shown to supply this path and earlier visited
nodes; this lemma does not replace that source execution proof.

## Source binding and scope

`source_dfs_adoption_binding.py --check` passed on the actual immutable input
bytes. It compares full AST templates for the two parent-walk helpers and
checks the actual hybrid visited-before-guard order, helper call, mutable-child
clearing loop, Tree child snapshot, both visited filters, graph re-parent calls,
initial actual LCA/remove/add and `insHybridDFS(r,y,ts)` target binding.
Full helper/hybrid/Tree-mutator AST hashes and lines are retained in
`DFS_ADOPTION_SOURCE_BINDING.json`. The earlier complete early-return source
binding also passed unchanged.

- `dfs.py`: `46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c`
- `graph.py`: `d619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd`

No manuscript, Python backend, original checker, caps or previous source-binding
flags are changed. No physical allocator/ABI/GC/GIL/compiler work is added.

## Exact residual clauses and next finite job

Whole D3 remains partial. Next derive the actual attached heap from literal
Tree remove/add and extract the first-graph path from the actual mutable stack,
current child snapshots and ordinary represented tree fields. Derive visited x
before y rather than taking a path or visited certificate as an input. Then
prove the target parent and incoming-list frame through the source clear/adopt
calls: graph-search x must never execute, and visited prevents later adoption
of x/y. Include ordinary storage/alias requirements with their source binding;
the earlier guard frames already preserve every compatible alias without
separation. Combine normal suffix adoption with those complete early-return
frames before promoting the entire D3 row.

Snapshot restoration, D1/D2, source construction/history and repair/caller
correctness remain in their exact separate scopes. Existing physical gaps and
counterexamples remain honest. Both paper flags remain false and the persistent
Goal active, reducible first. Full audit and immutable checkpoint follow.


Full original audit observed terminal exit 0 at 2026-10-07T23:02:11.470101+00:00:
**675 sources / 5,769 audited roots**, exact Lean 4.35.0-rc3. All 34 new
roots use accepted logical axioms; all prior Lean bytes and root axiom sets
are preserved. Preservation validator passed with 31
protected inputs unchanged, including both earlier D3 source-binding artifacts,
original checker/resource controls, manuscripts and all physical source flags /
retractions. Only D3 appends roots and precise remaining clauses; statuses and
counts remain honest and unchanged because the entire row is not yet closed.
Queue refreshed from this audited ledger. Both paper flags false; Goal active.
Next finite job: actual attached heap and mutable-stack path extraction, then
visited-derived target preservation through the rest of the actual suffix.
Immutable checkpoint requested next.


Immutable checkpoint observed after request terminal exit 0 and actual local
result.json read: `20261007T230304Z-5778d47bcf94`, commit `5778d47bcf94e268571bb032aa2fb6dbfd2b12a0`,
checked 2026-10-07T23:03:13.548372+00:00; **675 sources / 5,769 roots** under exact
Lean 4.35.0-rc3. Sources atomically committed; all original checker constraints
passed. Claims SHA-256: a096add888f2545bb70044335792e6416038e7be8e5e31a489c290b361b7d36e.
Bundle SHA-256: f8c6ba45f35a6c84a943ccfec647a1c58c63a0e0036e43c21bf92e4e759d096c.
Artifacts SHA-256: 9ba3ea71c0d627d45401f8a7e0e4073a3a39610a3a9b2ec196fb4e6b8d1b8dbf.
Both paper flags false; Goal active. D3 remains partial. All prior proofs and
counterexamples preserved; queue refreshed from audited claims and this checkpoint.
NEXT: derive actual attached heap and first-graph path from the mutable source
stack/current Tree child snapshots, then visited-based target-parent preservation.
The child-parent equality in FirstGraphPathRun is a represented-tree consistency
fact to be derived from those snapshots, not a claim that Python performs an
extra parent lookup at child selection, and not a supplied correct-path certificate.
Existing source guard frames already cover every compatible field alias.
No physical runtime expansion or whole D3 promotion is justified by this batch.
Trusted Stop captures these documentation/queue updates before the next Goal turn.
