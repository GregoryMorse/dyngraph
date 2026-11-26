# Lazy first-hit row under the existing computational model

This packet implements [the frozen card](FIRST_HIT_ROW_CARD.md). The word
state combines the already accepted tree tables/native RAM with the existing
position dictionary. Trees and logical record lists are proof views. No
Python, interpreter, compiler, ABI or concrete allocator semantics are added.

The guard reads suffix-mark and hit flags and the stored position. The
position/cutoff predicate supplies the retained-prefix visited view. Its
extra eager position read is charged even if a mark would suffice. No prefix
is enumerated, copied or initialized by this procedure. The settled-parent
query reads actual raw-parent/root-membership replies and a position indexed
by that actual parent (or the root default). That extra eager read is charged
in all branches. Word-valued position replies follow from the physical model
and representation; the threshold has an explicit finite-word domain.

The full step dispatches on those replies, invokes accepted assignment only
when required and writes the actual hit flag on the resulting scalar table.
Its post-state is exactly the original `PaperFirstHit.step` state. Source
correctness gives the original first-hit field operation, full tree validity,
pivot presence and an unchanged pivot level. A skipped guard's negation
derives distinct/non-root target facts from the old visited invariant.

The existing tree-scalar field named `done` stores this replay's hit flags.
It is distinct from the leaf search's done store. The outer composition must
thread/reset these actual stores; names alone justify no alias or free reset.

After the recorded six-attempt review, `PaperFirstHitPositionJoin` exposes
the projected reply, unchanged complete tree cursor/model state and concrete
mean of the SAME existing position query. Settled decoding uses that typed
interface; no runtime procedure or algorithm definition is replaced. The
original 17 targets remain fixed, with one necessary interface theorem added.

The row executes this step for every actual candidate in its input adjacency
row. Induction derives each next represented/native state, semantic tree,
common dictionary records/cursors, level-increment room, frontier margin and
record capacity from the preceding result. No invariant of an unexecuted
future state or scan multiplicity is an input. List recursion supplies
termination; every neighbor and every wrapper is charged. The existing
stored adjacency reader supplies the row and its degree in the outer join.

Generic query composition states the cost in terms of its computed semantic
word/request counts; the concrete guard and settled clients discharge those
counts. All means concern the SAME retained seed, including correlated
layouts from preceding operations, and use finite-sum linearity.

| Procedure | Complete retained-seed mean bound |
| --- | ---: |
| Lazy visited/hit guard | 8,388,608 |
| Raw parent/root inspection wrapper | 8,388,608 |
| Settled-parent query | 16,777,216 |
| One visited/hit flag write | 4,194,304 |
| Full first-hit step | 536,870,912 |
| Complete row of length k | 1,073,741,824 (k+1) |

Lean's finite sums multiply these constants by `PaperAffineHash.samples width`.
They are conservative model-operation bounds, not runtime latency claims.
Flag writes permit true/false and visited/hit fields; the outer reset loop
still must call and charge them on its actual touched keys.

The row derives at most 40k extra records per tree table. Its sufficient old
room is 40k+1, child/root identifier margins are 4k/2k, and the old pivot's
level increment has room. Actual preceding growth and source level/frontier
frames discharge intermediate domains. Positions remain logically read-only.
These are local numeric domains; D4 must instantiate them through histories.
Growth alone proves no simultaneous-space theorem.

Outer suffix resumption/marks/reset and the stored-row graph join, head and
boundary clients, D2/D3 complete active/all-entry composition, D4 global
domains/model space, corrected component accounting, ordinary BFS and S08
retain their exits. This component closes no whole-paper claim.
