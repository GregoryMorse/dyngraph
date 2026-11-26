# The composed tree controller and its model

This is the D1 dependency specified by [the card](TREE_CONTROL_CARD.md), using
the existing mathematical dictionary/native-record model and original
`PaperTreeEdits` source pseudocode. It adds no runtime or compiler semantics.

`PaperTreeReparentWord.reparent` executes preparation, real-edge attachment
and coupled level read/write on their actual returned tables and native RAM.
Its proof derives the prepared attachment preconditions, target presence and
the new parent's unchanged level from the original input model. The related
source theorem gives the exact parent/level field update.

`PaperTreeControllerWord.assign` executes the actual raw-parent query and
branches on its reply. The same-parent branch writes only the level; the
other branch executes full reparent. Inspection also reads real-root status;
that extra constant query is charged. The original non-root-parent condition
is retained when identifying the `FirstHitStore.assign` operation: a dummy
raw-root parent is not automatically a real root edge.

`cleanup` executes preparation and full node removal. `prepared_leaf` derives
the required absence of prepared children from the original leaf invariant
and preparation's decoded-parent update. It neither assumes the intermediate
leaf invariant nor scans a child list. Source correctness identifies the
erased fields, parents and presence flags.

All three procedures derive common logical post records/cursors, models of
every actual dictionary, full tree representation, native memory equality,
bounded source fields and actual record growth. Correlated physical layouts
under the SAME retained seed are allowed; finite-sum linearity composes the
existing means without independence between stages or tables.

| Procedure | Full mean bound | Sufficient initial per-table room |
| --- | ---: | ---: |
| Reparent | 67,108,864 | 32 |
| Assign | 134,217,728 | 32 |
| Cleanup | 67,108,864 | 24 |

Lean finite sums multiply each mean constant by `PaperAffineHash.samples width`.
The constants include every executed dictionary/native operation and wrapper
charge, not just request tokens. These are conservative operation counts,
not empirical latency claims. The room margins concern word-address capacity;
actual growth is derived (at most 32, 32 and 24 records per table respectively).

Intermediate room is discharged by preceding concrete growth. Reparent uses
preparation's 12, attachment's 12 and the level client's 2; cleanup uses 12
and 12. Source frontier growth is also proved: reparent/assign add at most
four child identifiers and two root identifiers; cleanup at most three/one.
Old increment room for the selected parent is explicit for reparent/assign;
cleanup derives root increment room from its valid root level zero.

Local domains must still be derived along whole histories in D4. No total
cost, desired output, new invariant, scan multiplicity or expected bound is
an input contract. Record/frontier growth alone proves no simultaneous live,
inactive, transient, scratch or migration-space bound. The remaining exits
listed in the card retain their original meanings; no whole claim is closed
by this controller component alone.
