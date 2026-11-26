# Checked public-module composition: 737 and 740

Lean 4.35.0-rc3 checked 39 additional named statements. All 475 development
statement types and their transitive axioms were checked again. The allowed
axioms remain propext, Classical.choice and Quot.sound. These counts are not
additive with the registered inventory or the accepted backend inventory.

| Check | Component | New statements | Result |
| --- | --- | ---: | --- |
| 737 | CPUOperands | 5 | The exact specialized source/register-load/field-read order, including private fields, lowers through the existing compiler; actual operands, safety and Cache are derived from initial representation. Bound 80. |
| 737 | CPUHashCaller | 11 | The original binary, product, amount, shifted and full hash procedures compose against the same PhysicalABI hash reference. Bounds 160 for a binary body, 114 for the hash shift, 434 for full execution and 519 including the actual 85 bank writes. |
| 740 | CPUStackOps | 11 | Every supported original stack atom has actual data-address separation, compiler correspondence, reference result and an execution bound of 56. |
| 740 | CPUStackCode | 7 | The original supported code tree, both branch continuations and enclosing instructions compose. Intermediate safety and Cache follow from actual prefix effects. Bounds are 56 times source nodes and 448 per supported instruction. |
| 740 | CPUCallbackCore | 5 | Initial CoreRep supplies a typed readiness witness. The original callback runs at the actual restored prestate and yields full-bank, core, stored-reference and Cache continuation. Charges are native allowance plus 55, or plus 140 including bank installation. |

The callback theorem does not identify its raw-memory trajectory with a call
started from the unmodified logical memory. It uses the actual restored source
view. The stack layer's original wordBlock exclusion remains explicit; the
enclosing native-callback path must handle that case. Initial representation
and Cache are premises. Future readiness, output and cost are not premises.

The literal charges count the stated prepared VM execution and bank writes.
They exclude source/AST construction, stored enclosing controller/code/source
ownership, allocation/deallocation and enclosing lifetimes. They are not
Python latency or a total-RAM theorem. No Python, manuscript, benchmark or
table source changed, so these proof changes require no runtime-table replay.

Migration 733 freshly compiled 831 dependency modules with module headers and
public interfaces. Every original/migrated source pair is hash-pinned and the
transformation was independently reconstructed. Original sources and their
receipts were preserved. The first hash candidate failed after those builds;
its failure is retained. Later checks reused only exact source/object pairs.
The 737 and 740 closures contain 833 and 836 modules respectively. The largest
migrated dependency is 655 physical lines. New modules and generated audit
roots satisfy the 10,000-line limit.

Failed 734–736 hash inputs and logs are retained. The kernel recursion issue
was fixed by a generic three-program execution equality, without increasing a
limit. Failed 738–739 stack/callback inputs are retained. Those repairs move
only proof-local opacity annotations; runtime definition bytes, theorem
headers, claims and bounds are unchanged. Strict warnings-as-errors stayed on.

The active card is 740–745, entered at 452 named statements. Check 740 adds 23,
giving 475 in 81 named development modules. Next, compile the same original
supported stack-instruction lists with an execution charge linear in list
length, derive their intermediate representations, and instantiate the actual
frame save/callback/restore path. Then compose mixed controller trajectories.

The six full deliverables remain open: finite controller/source/code encoding
and ownership, construction and lifetime accounting, total simultaneous RAM,
the same complete Core/Step/initialized History physical composition, graph
expected time, and the final source/kernel/CI/public artifact/referee/Palomar
gates. Ordinary BFS and both manuscript claim ledgers remain in scope. No
whole-paper or final imported-kernel acceptance is claimed.

The exact current inputs, reports and type/axiom output are in
R11_public_component_740/sources.zip and results.zip. CURRENT_PUBLIC_SOURCE.json
and R11_NATIVE_COST_ROUND_PROGRESS_740_745.json identify their hashes and scope.
