# Ordinary insertion: unreachable-tail first return

`ArxivBFSUnreachableInsertion.lean` proves seven statements, culminating in
`first_return_correct`. Inserting an arc from an unreachable tail leaves the
same BFS order, shortest distances and parents valid, and preserves earliest
predecessors. This includes a proof that no new reachable walk can first use
the new arc. The existing guard returns unchanged when its tail-level read
is absent. Connecting that read to unreachability uses an explicit old
stored-level-domain hypothesis, alongside old validity and earliest parents.
No prospective validity, output state or operation count is assumed.

All18 dependency modules were rebuilt on .111 using Lean4.35.0-rc3. The seven
literal statements, allowed axioms and a fresh kernel replay including imports
passed under8GB/no swap in93.47s. Sources and evidence were retrieved and
source hashes matched. The local180s replay timeout is preserved separately
with zero acceptance credit; all checks were repeated on the server.
The replayer is Lean's bundled checker, not a separately implemented kernel.

This closes the mathematical unreachable-tail clause under the stated old
invariants. BFS:11 also includes a reachable-tail inert case, which remains
open. Actual initialization and update preservation of the stored-map domains,
the Python heap/interpreter correspondence, repair loops, termination, runtime,
total RAM and the full R15 gate remain open. The earlier literal AST prefix
check supplies source correspondence evidence, not a Python semantics proof.
The canonical manuscript verification sentence is unchanged. Registered7370
and overlapping component receipts are reported separately.
