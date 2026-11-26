# Native query, unlink-chain, hash, ingress and bank fronts

Proof credit requires a passing `R11_native_composition_audit_receipt.json`
with complete fresh component sources, printed statements, allowed axioms
and fresh combined kernel replay. Candidate screening alone is insufficient.

`Preparation` executes the actual setup callback and previously verified
fuel arithmetic. `Query.run` composes that preparation with the state-only
native lookup, with a separate profile and proved erasure. Its target is
the same `PhysicalKernels.query`; the charge is setup allowance plus 30,
then the existing lookup factor times the same reference lookup profile.

`UnlinkEdges` and `UnlinkChain` execute root-frame pushes, actual unlink
preparation, native unlink, restoration, head-register writes and the actual
head-write callback. The target is the same `PhysicalKernels.unlinkChain`.
The charge is allowance+240 for entry, the existing complete native unlink
charge, then allowance+392 for exit. The existing depth invariant, physical
representation, reference visits and initialization charge are retained.

`Shift`, `Operands`, `Binary` and `Hash` implement the same multiply-shift
hash as `PhysicalABI.hash`. Right shift is an explicit word-RAM primitive
with the existing physical hash's logical-shift semantics. It extends the
earlier primitive vocabulary by that operation; natural-number division
and exponentiation algorithms are not asserted to have unit running time.
Masked multiplication/subtraction retain the original data modulus.
The complete three-stage hash costs at most 57 abstract word operations.

`Ingress` exposes 29 actual incoming common-word registers and a complete
50-register CPU inventory. Each transfer costs at most six operations; all
79 destination words cost at most 474. `BankFront` composes transfer with
the actual argument/ports-load and setup/refresh callbacks, targeting the
same physical setup and refresh routines. Its hashed front also composes
the native hash. Input preservation uses a generic intermediate result to
avoid expanding ROM/program bodies during proof conversion.

The entry conditions are backend/cache representation and an explicit
representation of already present incoming registers. There is no desired
cost, termination or reference-answer contract in executable state.
Constructing these incoming words and the code/cache catalogue, charging
allocations, and proving simultaneous ownership/lifetimes are still required.
The 50-register ingress and 22-register unlink wrappers have not yet been
joined into an initialized whole-program RAM theorem.

The detailed primitive scopes and exclusions are retained in
`R11_NATIVE_PREPARATION_MODEL.md`, `R11_NATIVE_HASH_MODEL.md`, and
`R11_NATIVE_INGRESS_MODEL.md`. All counts concern abstract word-RAM
operations, not Lean evaluator allocation or CPython latency.

Full bank API (including the separately drafted bank query), erase,
controller, Core/Step/initialized History, incoming/compiler/cache/control
construction and allocations/lifetimes, simultaneous total RAM, graph
expected time, whole-source/CI, manuscripts, runtime evidence, public
artifact, referee and submission gates remain open. Registered inventory
7370 is not increased by adding overlapping component audit counts.
