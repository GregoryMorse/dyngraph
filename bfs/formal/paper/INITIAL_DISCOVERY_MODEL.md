# Initializer discovery-tree execution

This is a necessary traversal dependency of D3 deliverable 1, under the
[frozen complete initializer target](INITIALIZER_COMPOSITION_TARGETS.json).
Paper anchors: `LEX:extra:setup`, `LEX:thm:correct`, `LEX:thm:complexity`
and `LEX:complexity:probability`. It adds no major obligation or completion
gate. It reuses the existing indexed tree, row, scalar and dictionary
primitives and their proofs; it defines no new field or key encoding.

The procedures construct the three independent logical tree dictionaries
with default empty rows and paid root level/presence writes. Identical empty
mathematical dictionary values denote distinct fields of the ADT state;
no host pointer aliasing, copying or allocator assertion is made. All three
dictionary initializations are included in the operation charge. Empty
visited/done/boundary scratch follows from their initial default values.

The graph procedure executes the existing outgoing-row read and passes its
actual returned vertex list to discovery. Every neighbor causes a real
presence query. Its actual reply chooses the no-change branch or the
existing indexed reparent procedure. Each later call consumes the preceding
returned tree, dictionaries, cursors and native list state. Self loops,
repeated hits and already present vertices retain their tests and charges.

The computed rooted order and existing shortest-path/discovery results
derive each pivot's presence and level. Fresh root models, intermediate
validity, word margins, record growth and traversal multiplicities are
conclusions. The parameterized loop theorem exposes only its old entry
invariant; the computed-order caller derives it from the input graph and
the accepted automatic search. No order, future tree, ready-pivot schedule,
scan bound, next dictionary family or total expected cost is assumed by
that caller. Recursion is structural on finite rows and the computed order.

The cost is actual bounded-word work plus execution of the already proved
dynamic dictionary primitives, including resizing, on one retained uniform
affine seed. Logical graph contents, order and branch replies are independent
of that seed; layouts may depend on it. The proposed bound is a constant
times `B = 1+|V|+D_out(V)+D_in(V)`. This is an unconditional expected
operation bound, not conditional latency or a seed-adaptive guarantee.
Finite input word/capacity margins remain explicit; D4 must derive global
history domains and simultaneous mathematical space.

Status: accepted component at submission 09, with no major-obligation or
whole-paper completion credit. Fresh Lean 4.35.0-rc3 source/type/allowed-axiom/
imported-kernel replay passed for 581 modules, 3,060 statements and twelve
new results. [Exact receipt](INITIAL_DISCOVERY_ACCEPTED.json).
The complete initializer mathematical contract was frozen before these
helper drafts. Exact Lean algorithms/statements were frozen after the
initial complete drafts and before submission 01; this is not described as
a pre-helper Lean statement freeze. At most six submissions per unchanged
approach, followed by substantive source-bound review. No statement may be
weakened or resource cap raised to obtain a pass. Diagnostic compilation
is not exact-type/axiom/fresh imported-kernel acceptance.

The first root-helper header left the seed's implicit width unresolved.
[The pinned repair](INITIAL_DISCOVERY_WIDTH_QUALIFICATION_REPAIR.json) only
qualifies two existing calls with the theorem's existing `width` parameter.
It preserves the intended target and all algorithm definitions; the original
header never elaborated. Exact first-source and failed-log hashes remain
available. Receipt wording must disclose that header-text change.

The whole initializer still must compose the accepted automatic search,
this tree traversal, mathematical order/position/rank, boundary/cache
construction and certificate scratch lifetime. Raw API dispatch and complete
initialized histories remain the next D3 deliverables. D4, corrected component
accounting, ordinary BFS and S08 retain their existing exits. No Python,
interpreter, ABI, compiler, packaging or concrete-allocation gate is added.
