# Dynamic scalar and predecessor clients

This packet discharges necessary parts of D1/S03/S04 for
`LEX:thm:complexity`, `LEX:complexity:probability`,
`LEX:lem:correction` and `LEX:extra:child_index`.
The [card](TREE_CLIENT_CARD.md) fixes its targets and exclusions. It adds no
major obligation or whole-claim closure.

## Scalar fields and actual requests

`PaperDynamicScalar` stores parent, level, presence, visited, done and boundary
fields under tag 8, with owner selecting the field and slot selecting the
vertex. It uses the existing word dictionary. This tag is disjoint from the
previous tags 0–7; the local width convention is `2*bits+4 <= width` and
`bits >= 3`. Keys and optional values must fit their stated word domains.
Flags use absent/one for false/true.

Grouping scratch also uses tag 8 in its own dictionary. This scalar interface
does not assert separation from those scratch entries. Whole-update composition
must keep these tables distinct (as with existing independent graph/child/root
tables), or prove an injective namespace change on freshly checked sources.
The unrelated-key frame is not a frame for a colliding grouping key. Separate
tables still require their actual operation costs and aggregate space counts;
the existing D2/D4 obligations retain those joins.

`Store` is a mathematical view of dictionary contents. It is not a host
closure evaluated at unit cost or a function stored in a dictionary word.
Executable reads and writes send actual dictionary actions and have no
source-map argument. Their exact representations, bounded post-fields,
unrelated-key frames and full retained-seed means are proved. The 64-word
request charge covers bounded encoding and dispatch; dictionary internals
are included through the existing proved dictionary operation law.

`PaperScalarMaintenance.node` reads the root level on insertion and performs
three actual writes for parent, level and presence. Removal erases those
three fields. `node_project` ties the result to the **scalar projection** of
the original `PaperTreeEdits.addNode` / `removeNode`. It does not claim their
child lists have been composed with this client. The old linked-row clients
remain available for that join.

Flag marking and reset execute one actual write per list entry, including
duplicates. The proof derives their final store and complete meter by list
induction; it assumes no visit multiplicity or desired post-invariant. Other
fields are preserved. Input lists are already materialized algorithm inputs;
constructing the caller's list remains charged by that caller.

## Actual predecessor scan and neighbor composition

`PaperPrefixScanWord.choose` reads a candidate's stored position and, when
required, reads the current best candidate's position. It implements exactly
`PaperTreeHeads.choose`, including self-candidate, missing-position, cutoff,
empty-best and comparison cases. The scan derives bounded returned candidates
and preserves logical records. List length is its recursion measure.

`PaperNeighborScanWord.program` reads stored neighbors using the accepted
actual head/count/native-cursor program, then scans those returned values on
the SAME dictionary records. Its result equals the source predecessor scan
on the actual source row. The bound uses the actual returned degree, not a
caller-supplied scan count. This procedure starts at its supplied row state;
the complete preceding edit/head/tree operation is still a composition exit.

| Actual procedure | Complete scalar words | Real requests | Full mean bound |
| --- | ---: | ---: | ---: |
| Scalar read or write | 64 | 1 | 1,048,576 |
| Node scalar metadata | <= 1,024 | <= 4 | 4,194,304 |
| Mark/reset k entries | 128 k + 64 | k | 1,048,576 (k+1) |
| Predecessor scan of k entries | <= 1,024 (k+1) | <= 2 k | 1,048,576 (k+1) |
| Stored neighbor read and scan, degree d | <= 2,097,152 (d+1) | <= 2 d + 2 | 8,388,608 (d+1) |

These are conservative operation bounds, not latency measurements. Lean's
finite-sum means multiply the last column by the number of seed samples.
They concern the SAME reply-driven execution, including dictionary internals.
Logical records and cursor are common across the seed family; physical layouts
may depend on their retained seed. No fresh independent layout is assumed.

## Local domains and remaining joins

Scalar insertion has explicit local increment room for `level(root)+1`.
Scanning's word interpretation requires bounded threshold, vertex labels and
stored positions; `query_word_domains` states the operand/key bounds. Initial
best candidates and all returned candidates are bounded inductively, so the
queries stay within the represented key domain. The pure source/meter
equalities also hold for abstract naturals; the word-RAM mean claims carry
the local input-word domains. Dictionary record-room margins depend on the
derived request count, never an assumed desired runtime bound.

D4 must derive these local domains along the actual finite history and prove
simultaneous live/transient/scratch/migration space and reclamation. These
clients do not prove that global instantiation or a host allocation theorem.
Full child-list/scalar/tree composition, reparent and first-hit/head/boundary
maintenance, SAME active/all-entry composition, corrected component accounting,
ordinary BFS S05-S07 and final S08 remain open. No Python, interpreter, ABI,
compiler, packaging or concrete host-allocation proof gate is introduced.
