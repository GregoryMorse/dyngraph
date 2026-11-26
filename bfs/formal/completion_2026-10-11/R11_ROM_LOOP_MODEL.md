# Word counter, counted ROM loop and actual loader store safety

This component extends the immutable attempt-413 instruction-step result.
Acceptance requires its own fresh source/type/axiom audit and combined
kernel replay. Candidate screens alone do not accept proofs.

The counter initializer loads a word pc and stores it at the reserved RAM
header using computed base-plus-offset addressing, in exactly five native
events. Counter advancement adds one to the CPU pc and stores the result
at that header in six events. The header is proved disjoint from every
instruction record below the actual catalogue capacity. Its writes preserve
old typed source RAM and loaded instruction records. In particular, counter
startup after the actual initializer preserves the entire installed native
instruction corpus. Computed base/mask metadata is derived from initialization.

The cycle executes instruction fetch/dispatch, counter advancement and a
word-fuel decrement. Its event length is at most 35+6+3=44. Subtraction uses
the existing two-event saturating implementation. The cycle preserves the
loader-observable RAM, x/y/z and protected metadata exactly as a reference
loader step followed by writing the next RAM pc. Private CPU registers may
differ. The cycle's fuel value is exactly the old value minus one.

The recursive loop is controlled by that actual finite word-fuel register.
Each guard loads a zero word and makes one equality decision. A theorem
identifies this decision with the primitive machine's common-word comparison.
There is no externally supplied recursion allowance or truncated fallback.
Strict decrease proves termination; the returned count is bounded by
46*N+2 for initial fuel value N, including the final zero test. The final
fuel value is zero. This bound holds for every input state. Loading the
initial fuel value is not included in this literal loop bound.

`Safe` is a recursively defined property of every reference loader-plan
prefix: each store target lies before the old layout's past address. It
is proved for value construction, each field emission, complete images,
controls and ready plans, then instantiated for every actual 49-form
catalogue entry. It is not supplied as a field of a machine or certificate.

The count unit is the existing common-word machine's literal, move,
load/store, arithmetic/bitwise operation or comparison. These deterministic
counts are neither CPython latency measurements nor an expected hashing
bound. Counter/fuel state and source data use the same constructed word width.

Still open: compose the entire loop with reference-plan execution, transfer
the proved prefix store safety to its actual runtime states and prove ROM
readonly lifetime; initialize/read the directory and fuel; replace the
functional cached caller; charge initializer/bootstrap/controller construction
and allocation; prove simultaneous live RAM/stack ownership; compose through
the SAME complete backend/Core/Step/initialized History; transfer graph/suffix
expected time; and finish whole-source, CI, manuscript, public-artifact,
referee and submission gates. No full R06/R11/paper gate closes here, and
there are no shipped Python or performance-table changes.
