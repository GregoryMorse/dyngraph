# Concrete backend target and stored shifts:721

Screen721 passed18 new statements in3 compiled modules under the pinned
Lean4.35.0-rc3 toolchain. All390 literal types and allowed axioms were checked;
66 exact source/object pairs from718 were reused. Independent validation and
CURRENT_NATIVE_CHARGE_EXTENSION_721.json pin the retrieved source/results.

The compiler consumes every constructor of the existing BackendMachine.Program:
metadata core, extra-field read/capture, sequence, branch and callback. The
physical target executes the existing emitted primitive programs and staged
native callback. It also supports the existing standard word-RAM left/right
shift operations with actual surrounding bank loads/stores.

| Component | Checked physical charge and effect |
| --- | --- |
| Field read/capture |4 primitive events; full bank/outside-memory representation of the SAME existing backend execute step, without a memory-address-safety hypothesis.|
| Metadata block |At most8 times its existing source events; full representation under the existing explicit translated-address-safety predicate.|
| Branch prefix |4 actual literals/loads; memory unchanged and actual compared words equal the source ordinary-register values. Target comparison adds1 before the selected arm.|
| Bank-backed left/right shift |7 operations, including one explicit unit-cost word-RAM shift; full representation against the SAME existing BackendShift/BackendLeftShift.step.|
| Callback binding |The actual restore/native-call/commit execution, derived post-readiness and charge at most NativeCall.allowance+55.|

The single shift operation has the same word semantics and unit-cost machine
assumption as the existing algorithm. Its surrounding6 operations are emitted
bank accesses. This is not a Python timing or allocation claim. No shipped
Python, manuscript, table or benchmark source changed.

The compiler and target syntax are present for all backend constructors; the
checked semantic bindings above are leaves and the branch prefix. Whole
interleaved-program equivalence, selected-charge transfer, and readiness at
every real callback prestate remain open. The target still uses structured
control at the specification level: finite stored controller code, fetch/decode
refinement, continuation ownership and construction have NOT been discharged.
Memory agreement outside the CPU bank does not imply equality of different
raw native-call trajectories. A proved observational refinement or the required
access/liveness invariants must bridge that distinction.

Attempts719/720 are preserved exactly. Revision720 quotes a reserved identifier
and adds the existing left-shift import. Revision721 parenthesizes the full
register-read operands in a malformed branch theorem application; its runtime
definitions are identical to720. These are explicitly reviewed source
corrections, not raw-header-identical proof-only retries. The18 obligations,
emitted operation targets and resource limits were retained.

The716-721 card adds27 development statements overall, including9 callback
continuation statements from718. It closes zero full deliverables and grants
zero final-audit credit. Accepted641/3383 and registered7370/2316 remain
unchanged and are not additive with390. Total RAM, same Core/Step/initialized
History physical composition, graph expected time, ordinary BFS, both corrected
manuscripts and final fresh-source/imported-kernel/CI/public-artifact/referee/
Palomar gates remain. Next: compose the complete existing shift suffixes and
their reference refinements, then the real surrounding controller routines.
