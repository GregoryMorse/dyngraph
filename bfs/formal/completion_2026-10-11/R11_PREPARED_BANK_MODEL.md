# Preparation-inclusive phase, loop and bank-operation costs

The accepted receipt identifies the checked statements and exact source bytes.
This component preserves all 80 predecessor sources from the accepted per-call
preparation/setup checkpoint. Runtime definitions and the shipped Python are
unchanged. The new observers follow those runtime definitions with actual
preparation-inclusive leaves and prove full-state output erasure.

PreparedPhase.tickProfile invokes SourcePreparation.wordProgram at phase six
of a word instruction and returns its constructed Store. Other phases execute
the actual StackPhase.tick. The recursive phase observer charges 64 selected
control/action units per nonterminal phase and 4 at phase zero. Word invocation
adds six outer units; a bank-kernel wrapper adds two more. Under the existing
six-phase word-width admission, the general word charge is

    wordSourceOverhead code + 64 * sourceBound code + 394.

The bank-kernel charge has a uniform envelope

    bankPreparationBudget + 64 * bankSourceBudget + 396.

Both budgets are instantiated on the actual complete bank word-kernel inventory,
using its proved completeness. The small-width output path also erases to actual
execution; the admitted-path cost theorems do not claim its cost bound.
The phase observer includes preparation at the invocation, rather than scaling
the old reference counter and calling it actual execution cost.

PreparedLoops replaces the executed word-kernel observer throughout actual
lookup and unlink. It follows the same finite-word fuel, tests, descend decisions,
private-stack pushes, pops, resume cases and unwind as the runtime. Its erasure
and cost proofs are rechecked for these new definitions. Visits and fuel are
derived from execution, not supplied as an input trace. Bounds retain their
visit-sensitive form. Nonword fixed-stack-list profiles keep the existing phase
units; the named input lists and code-only facts are included in the source
review. The enclosing constant includes the complete preparation charges of the
fixed save/restore caller programs used by put.

PreparedQueryCharge establishes equal physical/logical lookup visits on the
existing separated-heap representation. It derives reference and collision
charges for the preparation-inclusive query. PreparedUnlinkCharge similarly
connects the actual descent/unwind and root-chain wrapper to the logical unlink
and collision charges under its existing stack-capacity and layout assumptions.
These are instantiated representation invariants, not a supplied desired cost.

PreparedMutationCost replaces the save/restore caller leaves by actual
preparation-inclusive caller observers. It composes complete put and overwrite,
including their second query, conditional restoration and insertion/failure paths.
PreparedBankEdges covers actual setup-followed-by-hash, return and refresh. Their
uniform envelope includes the concrete caller/ABI source programs and both
destination cases. PreparedBankQuery separately gives the query-specific bound.
PreparedBankCost composes query, put, unlink, plant, close and refresh with full
actual-State erasure, representation correctness, and comparisons to the same
logical/reference and word-work measures. Bounds quantify over arbitrary
incoming states satisfying the stated actual layout/separation/admission
conditions; no selected-resource trace is required.

PreparedEraseCallCost composes protected unlink callbacks, conditional relocation,
plant/close and refresh. PreparedEraseCost includes the actual search, last-record
load, missing cases and complete compacting erase. Its tail-record WordProgram
uses the general fixed-source preparation/phase bound, not an assumed membership
in the bank-kernel inventory. Extra protected stack lists are covered by the
existing saved-only theorem; original/root/head input lists have explicit code-only
facts. Full returned-State/Outcome erasure and the same layout/separation/stack
admission connect these charges to actual erase correctness and reference work.

This extends the per-call result to bank operations and compacting erase. It does not compose the
new measure through migration/controller,
Core/Step or arbitrary initialized History. In particular, theorem names that
mention history entry states provide local-state instances; they are not a
sum over a full edit history. The older Physical*Cost initialized-history
counter and fixed-edit uniform-product average still use their original
source-work reference measure. No expectation is transferred to this new
measure without the remaining whole-history domination/composition theorem.
All remaining caller/frontend/frame/metadata variants must also be included.

The unit model remains source construction plus typed-interpreter actions.
Constant-function scratch creation is not physical scratch-slot allocation;
typed ROM closure writes/fetches and fixed source AST/list actions are not a
finished common-word allocator/decoder implementation. P04 common-word
code/control and ownership, P05 literal primitive normalization, P07 simultaneous
total RAM, P08 graph/certificate allocation, graph trace independence and
query/raw-world/prefix/per-update expected suffix bounds remain open.

Production Python, benchmark data and manuscripts are unchanged. Ordinary BFS,
manuscript reconciliation, global declaration registration, fresh whole-project
source build, reproducible GitHub CI, public pin and referee/submission gates
remain open. Neither complete expected-runtime nor whole-paper verification is
claimed.

The audit freshly builds the current component, checks exact theorem types and
allowed transitive axioms, and performs fresh combined Lean kernel replay with
pinned cached dependencies under Lean 4.35.0-rc3. It does not rebuild every cached
dependency from source and is not an independent kernel implementation. Failed
and intermediate passing attempts are archived with their exact original scope.
