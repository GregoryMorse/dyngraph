# Native bank unlink, plant, close and structural scratch preservation

Audit 499 adds 15 theorem checks to the accepted 2508-check component. It
freshly rebuilds all 211 current component modules and replays their combined
kernel environment, including imports, under Lean 4.35.0-rc3. The 595-source
closure uses 384 hash-pinned cached dependencies; this is not a fresh source
build of the entire project. All 208 predecessor sources remain unchanged.

The unlink endpoint composes actual hashed setup, the charged 51-register
adapter's depth initialization, the same native physical unlink chain and
the actual return callback. Its state-only run and counted profile have an
erasure proof. It refines `PhysicalBank.unlink` on the same input, proves
zero final depth, and bounds the selected executed word operations by
`5*allowance+1167+Unlink.factor*physical_prefix_visits`. No zero initial
depth register is assumed; the extra two-operation initializer is charged.

Plant and close compose the actual fronts, kernel and return callbacks,
refining the same `PhysicalBank.plant` and `PhysicalBank.close`. Their
selected word-operation bounds are `4*allowance+531` and `4*allowance+474`.
These use the existing physical-stack execution equality. The additional
structural theorem proves selected extra-word preservation through machine
sequences and both branch outcomes, instantiated for loads and register
writes. Preservation through the full hash/front for a put payload is a
separate, unaccepted development.

The primitive unit is the existing common-word backend machine's executed
instruction count, not Python time or allocation. Existing cache and input
representations are entry conditions. Constructing incoming/code/cache/
control words, allocations and simultaneous lifetimes remain unproved.
Put, erase/controller/Core/Step/initialized History, simultaneous total RAM,
graph expected time and final manuscript/source/CI/artifact/referee/submission
gates remain open. These results do not establish whole-paper verification.
