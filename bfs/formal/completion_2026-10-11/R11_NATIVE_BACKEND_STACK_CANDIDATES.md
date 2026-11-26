# Native physical-stack adapter: unaccepted proof candidates

The accepted entry remains attempt 441: 2169 theorem checks in 160 current
modules. None of the seven modules preserved in
`R11_native_backend_stack_entry_446` adds accepted proof coverage.

The candidate runtime extends the existing thirteen common-word registers
with eight explicit common words: SP, four saved fields, cursor, address and
value. Its register inventory has twenty-one members. This is the proposed
physical-stack adapter's register bank, not the complete enclosing
controller's register/storage bound. Stack payloads use the SAME RAM as the
dictionary and callback interpreter. No second heap or payload list is added
to the executable state. The existential typed state is proof-side only.

The runtime has actual moves between those registers and the ordinary CPU,
native common-word reads/writes/arithmetic, comparisons, and the accepted
RAM-loader/source callback. Pointer arithmetic masks to the existing data
width. Saturating subtraction retains the previous two-event expansion.

The candidate compiler targets `WordHashStackPrimitive.Code` with supported
stack atoms. It compiles base branches into actual word comparisons and
composes source reads, push/pop, register writes and pointer operations. An
unsupported `wordBlock` has no compiler value: its proof index is `False`.
The actual finite 49-form source bodies instead use the accepted native
callback constructor. Membership/placement in all higher backend routines
is still to be proved; this restriction is not whole-backend verification.

Candidate targets include atomic correctness and cache preservation, a
structural code refinement/count, and all non-word physical-stack
instructions. The proposed static count is at most seven times code nodes,
hence at most 56 executed primitive events for one compiled supported stack
instruction. These statements remain candidates, not proved cost claims.
Actual 79-register save/restore list composition is also still required.
Compiler/program construction and allocation are outside these literal
execution counts and remain explicit full-goal obligations.

Attempt 445 screened the machine, representation, write-frame and snapshot
modules, then failed in the action module. All four attempt-442--445 source
archives and diagnostics are preserved. Action diagnostics were corrected
in the successor-entry snapshot but have not been rechecked. Atomic and
compiler candidates have not reached a screen. No fresh combined kernel
acceptance has run for these seven modules.

Card 434--445 was reviewed against all six ORIGINAL deliverables and remains
incomplete. Card 446--457 preserves those deliverables and starts with these
candidates. Native callback substitution into SAME complete Core/Step/
initialized History, direct controller/continuation representation,
constructor/bootstrap/controller/data/stack ownership and allocation,
simultaneous RAM, graph expected time and whole-source/CI/manuscript/
public-artifact/referee/submission gates all remain open. The goal stays
active. No Python/runtime-table changes occur in this checkpoint.
