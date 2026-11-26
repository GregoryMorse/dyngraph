# Separated-heap query, overwrite and put costs

This component uses the existing `PhysicalStack.Rep`, bank geometry and
word-size admission. It does not require the entire physical and logical
heaps to be equal. Lookup-visit agreement is proved using kernel footprint,
guard agreement and step refinement under the existing separation relation.
The resulting query cost is bounded by reference work on the logical Store,
rather than reference work on a different physical Store.

Let `u` be the fixed allowance in `R11_LOOP_COST_MODEL.md` and let
`R = 2*u + 8`. Actual physical query costs at most `R` times the logical
query profile work. Query output representation and this charge hold over
the same incoming states. With valid lazy-bank representation and incoming
hash-query equality, the existing word query theorem gives a physical
bound of `R*2048*(1+collisions)`.

The caller profile uses the existing executed `FlatCaller.charged` body and
adds two invocation/return units. The fixed save/restore body bounds are 76
each, so their complete local selected charge is at most `u`. This is not
a free frame-copy operation: the constituent register moves and sequence
operations are counted by that existing body profile.

The overwrite profile charges its actual query, input instruction list,
overwrite WordProgram and six wrapper/control units. It costs at most
`O = R + 2*u + 6` times the existing logical overwrite profile. The query
inside overwrite is retained and charged, including when overwrite is
invoked after an earlier search in put.

The put profile follows all three existing branches:

1. Missing key with room: save, query, restore, input moves, insertion and flag.
2. Missing key without room: save, query and failure finish.
3. Existing key: save, query, restore, complete overwrite and success finish.

In addition to the child profiles, the common wrapper costs four units,
each guard uses existing `testWork` plus one, and the branch wrappers cost
eight, four and six units respectively. Set

`P = R + O + 6*u + testWork(missing) + testWork(room) + 30`.

Actual put costs at most `P` times the existing logical put profile. The
logical profile includes the first query, and on the overwrite branch the
full overwrite work, plus positive overhead; those facts absorb the fixed
physical overhead without discarding the second query. Branch agreement
is proved from the same saved/searched/restored representations used in
correctness. `put_correct_cost` combines representation and charge over
the same inputs. The old logical-to-word comparison yields `P*1024` times
word put work; bank/hash validity then yields
`P*1024*4096*(1+collisions)`.

Runtime definitions are unchanged and profiles allocate no runtime counters.
These are selected abstract word-RAM operation charges, not Lean/CPython
latency, final paper primitive normalization, or a simultaneous storage
bound. Static caller/program template ownership and all overlapping controls
remain separate obligations. Enclosing bank setup/hash/return, compacting
erase, migration/controller/Core/Step/History costs, actual seeded expectation
instantiation, total RAM, graph/original-label/allocator/suffix coupling and
expected full-update time remain open. Global registration, fresh whole-
project source/kernel/CI, manuscripts and submission gates remain open.
This component does not finish R06/R11.
