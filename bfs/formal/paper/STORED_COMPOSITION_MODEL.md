# Actual stored cut/correct/resume composition

Claim anchors: `LEX:thm:complexity`, `LEX:lem:fringe`,
`LEX:lem:correction`, `LEX:lem:events`, `LEX:extra:reclamation`.
This is S03.cost/maintenance. The selected procedure is
`PaperStoredComposition.update`, whose returned suffix and complete leaf state
equal `StoredExecutable.update`, the stored certificate update used by the
growing graph pipeline. Its correctness theorem is about this costed program.

## What executes

The program looks up actual leaf handles, runs memoized stored-parent walks,
computes stable groups with the already costed accumulator/reversals, drains
the indexed partition, clears actual cut nodes and cell/done indices, finds
the boundary using the held rows and maintained parent/cell fields, performs
the appropriate one of four list edits, splices the affected rows, seeds the
computed partition and resumes the actual leaf search. The corrected state or
a grouped cut is never supplied by the caller. Ghost shapes and graph orders
only specify old representations and prove the computed outputs.

`PaperFringeWalk` pays for every birth/parent/cache query and cache write.
Its height decrease is instantiated by `StoredExecutable.forest`, which reads
the real heap and derives strict parent decrease from `Supported`. There is
no hypothetical forest-invariant instantiation left to supply. Field and zip
passes are explicit costed loops. Stable grouping pays for all output key and
bucket reversals and derives their total mass from the computed accumulator.

`PaperBoundaryRows` pays for membership/seek/get, copies and the four edit
rules, including the singleton-hit undo merge. `PaperBoundaryLocate` executes
the actual cell/parent/root lookup and bounded root/child slot reads.
`PaperBoundarySplice` pays for surviving-row conses and the fresh-row append.
`PaperBoundarySurgery` uses the actual indexed reclamation/fork clients.
`PaperBoundaryRebuild` composes discovery, surgery, splicing and named seeding;
the seeding loop's member/row work is derived even for invalid stores rather
than supplied as a cheap partition-construction contract.

## Standard client model and the retained prefix

The model keeps scalar/control/record word operations and indexed requests
separate. A fixed-size record or cons is shared by handle. A payload traversal
is charged for each visited record. Fixed straight-line arms have explicit
bounded word allowances; compound loops sum the actual recursive clients.
Stores denote standard indexed ADTs, not the runtime of functional closures.
All labels, scalar fields and addresses must fit the selected word; the
global convention/range theorem remains a separate open S01/S04 obligation.
Counters are ghost accounting and are not executed pseudocode arithmetic.

An initial visited predicate over the retained prefix is represented by an
empty marked set and the old position index, not a copied prefix table.
`PaperPrefixView.read_spec` derives at most two plain indexed queries and 64
scalar/control words per read. `mark_spec` derives a one-request insertion and
exact logical agreement with visited marking. `finish_represents` constructs
the marked-set representation through every actual continuation branch.
Conservative substitution pays up to 64 words and two plain requests for
every client request; other requests are deliberately overcharged. Thus the
composed budget includes this view, without assuming prefix lookup is free.
Dictionary-internal collision/probing/resizing time is not included here.

## Derived theorem and exact limits

Each stage proves universal exact-result and operation normalization before
an old selected counter is reused. `update_refines` gives exact output and
at most `33554432*(old_charge+1)` complete word/plain-request units.
`update_correct_client_bound` then derives, from the old valid graph and
certificate representation, correct old suffix/residue enumeration and new
adjacency laws:

- A rooted new LexBFS order and terminal reachable coverage.
- The complete new leaf-machine model, exact replay-equivalent certificate,
  maintained done indices and the existing `2*(n+m)+3` certificate-node bound.
- An actual marked-set realization of the returned visited view.
- At most `8589934592*(s+D_out,new+D_in,new)` word/plain-request units, with
  `s=|remaining(V,pre++[pivot])|` and both degree sums over that same old set.

Old post-cut events are bounded from actual recorded replay, old degree work
is bounded by new successors because the edited tail is retained, and a real
active edit proves `s>0`, absorbing fixed overhead. The large constants are
loose normalization allowances, not measured latency or a tight estimate.
No desired next invariant, total cost, terminating run or scan multiplicity
is an input law.

`boundary_correct_client_bound` additionally matches the literal
`LEX:lem:correction`: the same computed correction has the exact amended
history, ordered live fringe and a history equivalent to the common new-graph
partial replay through the edited pivot. `History.Equiv` permits only
within-cell member permutations, matching the paper's set-valued cells; it
preserves branch kind/time, hit/miss order, empty children and done events.
The four list rules are the actual `PaperBoundaryRows.edit`, whose equality
to the old rules is proved. This is a whole semantic claim closure; dictionary
expectation and the outer time theorem do not follow from that closure.

This closes the certificate cut/correct/resume client-composition gap. It
does not close outer suffix enumeration, global order/parent/level/child/
boundary/cache/registration operation composition, dictionary expected time,
the global word/address convention, covered simultaneous model space,
corrected component accounting or ordinary BFS. The whole graph time claim
and whole-paper verification remain open. Python/interpreter/compiler/ABI/
host-allocation verification is outside the required scope.
