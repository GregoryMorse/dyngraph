# First-hit suffix and scratch lifetime in the mathematical model

Necessary D1 / S03.cost and S03.maintenance result for `LEX:thm:complexity`,
`LEX:lem:aux`, `LEX:lem:correction` and `LEX:extra:reclamation`.
The exact acceptance receipt is `SUFFIX_MATH_ACCEPTED.json`; the frozen
algorithm/statement contract is `SUFFIX_MATH_FROZEN.json`. Read the receipt's
status before treating the development as accepted.

`PaperFirstHitPass.run` executes the emitted suffix on one mathematical state:
indexed circular tree, sparse visited overrides and hit flags. Each pivot is
marked; its actual stored outgoing row is read; each returned neighbor executes
a lazy visited-prefix read, hit test and the existing settled/assignment
procedure. The next iteration consumes the actual returned state.
`run_equiv` identifies its full projection with `PaperFirstHit.run`; the
existing semantic correctness/invariant proofs therefore apply to this same
pass. There is no hypothetical correct future state or uncharged prefix copy.

The prefix representation is position/cutoff plus sparse marks. `candidate`
calls `PaperPrefixView.read` explicitly, paying its one/two requests. Indexed
tree clients use the existing constant-size pointer programs and dictionary
operations, rather than a scan of the children. The old circular graph model
justifies actual cursor traversal, complete row contents and reader cost.

`PaperFirstHitReset.run` traverses the SAME fixed graph rows for the SAME
suffix, clearing each pivot's mark and each yielded neighbor's hit flag.
Duplicate hits are charged again. It does not build a runtime touched-list.
Frame laws prove the first pass never changes flags outside these keys; exact
reset laws show that from fresh scratch both maps are false again everywhere.
Clearing scratch preserves the tree. The combined `PaperFirstHitFinish.run`
thus has exactly the original first-hit tree, with reusable clean scratch.
It intentionally does not return the reference pass's temporary flag maps.

Let `s = xs.length` and
`e = mass (fun p => (PaperGraphRead.row graph p).value.length) xs`.
For the actual old indexed-row representation, the same execution satisfies:

| Procedure | Complete scalar-word + plain-request volume |
| --- | --- |
| First-hit pass | `1048576 * (s + e + 1)` |
| Scratch reset | `32768 * (s + e + 1)` |
| Combined call, including setup | `2097152 * (s + e + 1)` |

The constants are conservative allowances, not latency measurements. The
existing graph-row edge/duplicate-free laws identify `e` with the required
stored outgoing-degree mass for the maintained graph. No row length, scan
multiplicity or total bound is an input hypothesis. Outer and candidate loops
structurally decrease finite lists. The existing reader proof derives its
traversal fuel from the represented row; no terminating call is assumed.

These are mathematical ADT costs under the explicit standard word-RAM model,
not the cost of evaluating Lean function closures. All scalar/control work is
bounded fixed-size work; dictionary calls remain separately metered. The
dictionary-internal expected-cost lift is still D2/D3. Global word/address
domains and simultaneous live/transient/scratch storage remain D4; neither
final tree equality nor a call-count theorem proves those space statements.
Head/boundary trace reconciliation, whole active/all-entry composition,
corrected components, ordinary BFS S05-S07 and final S08 also remain open.
No Python/interpreter/ABI/compiler/host-allocation proof gate is introduced.

The component audit uses only the 409-module import closure needed by these
three modules, with 2,179 theorem declarations including 19 new results.
The unchanged request-v2 driver checks 406 reused dependencies against the
accepted wordclients 06 source/object/kernel receipt, compiles the three new
modules and exact type/axiom roots, and runs fresh imported-kernel replay.
The separate 605-module firsthitjoin 03 receipt and seven whole-claim closures
retain their original scope; this is not a new combined 608-module replay.

Four of six permitted submissions were used. The first two fixed type
annotations and normalization in the source-equivalence/cost/frame proofs.
The third compiled the complete first pass and exposed reset normalization
and one unused typeclass binder. The fourth passed compilation, exact types,
allowed axioms and fresh kernel replay. Algorithms and theorem-statement text
remain identical to the first freeze; no warning/linter was disabled. The
unused typeclass was omitted rather than weakening a mathematical statement.
First/final source-only freezes and exact intermediate deltas are recoverable.
