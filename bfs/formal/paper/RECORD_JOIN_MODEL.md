# The same complete canonical recorder

Necessary dependency of `LEX:prop:verify`, `LEX:thm:complexity` and
`LEX:complexity:probability`, within the existing S02.interfaces/S04.expectation
exits. This is mathematical pseudocode in the explicit word-RAM/dictionary
model. Python, compiler, ABI, packaging and host allocation are excluded.

`PaperRecordWordProgram.record` executes graph measurement, the accepted
initialized named word search and the accepted certificate extraction in one
request program. Its extraction fuel and member fuel are computed from the
measurement result. It does not receive a correct stored state, output tree,
termination certificate, visit count or total-cost contract from its caller.

`PaperRecordWordMeasure` executes each immutable adjacency walk and counts
the resulting row using the existing charged list recursion. Its exact scalar
cost is `128*rowWork + 320*|V| + 64`, with zero dictionary requests and unchanged
records/cursor. Its measured sizes equal the original source recorder's.
`PaperRecordWordDomain.measurement_domain` also bounds every reached recursive
measurement-tail counter, size sum, computed fuel and row-count tail. No list
length scan or arbitrary-precision arithmetic is charged as a single word.

The paper inputs are a finite graph universe with distinct vertices, root in
that universe, a replay-valid rooted order, closed graph support and distinct
exact adjacency rows. `paper_bounds` derives order length, row mass, certificate
node count and vertex count. `source_model` derives the actual initialized
source state and root safety. `search_paper` instantiates the accepted word
search and derives its representation, numeric invariant and complete linear
cost. The source base projection justifies omitting visited from this static
observable procedure; it asserts no dynamic visited refinement.

The explicit numeric domain consists of bounded input vertex encodings, the
accepted read-only adjacency representation, `2*bits+4 <= width` and
`2*(|V|+m+4) < 2^bits`. The structural size margin derives the search counter,
slot, time and extraction-fuel requirements. The source shape/footprint model
then derives the encoded cell bounds required by extraction.

`record_correct` proves exact equality with
`PaperRecordingRecord.record`'s returned canonical tree, history equivalence
and the bound `3*|V|+2*m+3` on its weight. For `N=|V|+m+1`, the SAME program
has at most `8388608*N` scalar words and `65536*N` dictionary requests.
`record_mean` applies the accepted concrete dynamic-dictionary theorem to
the entire program with one retained hidden seed. Its finite-seed sum is at
most `34359738368*N*samples(width)`, giving the corresponding uniform mean
bound. Its explicit table-room condition is `65536*N < 2^(width-2)`.

These local representation/numeric conditions are visible, not global space
or finite-history instantiation proofs. The candidate comparison, identity,
leaf/rest/residue-map checks and output recoveries still need composition
with this recorder before the complete verifier expectation is closed.
Dynamic higher clients, simultaneous modeled space, corrected component
accounting, ordinary BFS and final claim/kernel reconciliation retain their
existing exits. No whole-paper claim is closed by this component alone.
