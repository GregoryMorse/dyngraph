# Generic prepared-invocation dependency basis

This component resolves the import prerequisite documented, with the old source
pins, in `R11_CODE_LAYERING.txt`. That historical document and all previously
accepted snapshots remain unchanged. The new review/receipt records the current
source graph and the explicitly changed predecessor files.

There is no new mathematical theorem. Eight generic theorem bodies move exactly
from `WordHashCodeRuntime` to `WordHashCodeInvoke`, alongside the same definitions
of the cell charge, runtime observer, Prepared record, prepare and invoke. The
kernel application theorem stays in `WordHashCodeRuntime` and uses that lower
generic API. The combined number of explicit theorem checks is unchanged at 1231.

Four predecessor source files change:

- FlatPrimitive now imports InteriorStore instead of PhysicalHistoryCost.
- CompiledCatalog explicitly imports PhysicalLoopCost, which it previously
  acquired through the overly broad primitive import.
- CodeMachine imports CompiledCaller rather than the physical CompiledCatalog.
- CodeRuntime becomes the kernel application layer and imports CodeInvoke plus
  CompiledCatalog. Generic definitions and eight proofs are moved out intact.

The separate source-graph review checks all these changes, exact preservation of
the moved bodies, and the new generic transitive closure. Generic invocation has
283 local source dependencies and no physical module, CompiledCatalog,
BankFootprint or interior-history dependency. Adding its import to PhysicalStack
therefore does not introduce the previously identified source cycle. All current
component import graphs are checked for cycles, and the full Lean component
audit rechecks source, literal types, allowed transitive axioms and combined
kernel replay. No source-graph check is presented as a substitute for Lean.

This is integration readiness, not integration. Physical stack/bank/Core/Step/
initialized History still does not call the prepared invocation. The original
primitive-normalization and simultaneous-RAM card is reviewed as incomplete
after its twelfth audit, with its full deliverables preserved. The next bounded
card must perform actual runtime substitution and compose correctness and cost
on that same initialized variant.

The next implementation must account for its preparation policy. If code images
are prepared once, construct the actual finite environment and prove its code
membership, width/layout and persistent-space facts. If preparation occurs during
an update, count its actual construction/installation work and simultaneous live
storage; do not reuse an invocation-only charge for that whole call. Actual
programs are fixed, so a proved bound on preparation per fixed program may be a
legitimate constant, but that bound and full inventory must be instantiated.

Complete P04 word-cell encoding, fetch/decode and full catalog ownership; P05
literal outer primitives; P06 actual initialized-history substitution; P07 total
simultaneous RAM; and P08 graph/certificate allocation interfaces remain open.
The later graph/query/raw-world and prefix/per-update expected suffix bounds,
ordinary BFS/manuscripts, global registration/fresh whole-source kernel/CI and
public artifact/referee/submission gates remain open as well. Shipped Python,
performance tables and the global 7370 registered checkpoint are unchanged.

The audit rebuilds current component sources and replays the combined kernel with
pinned cached dependencies. It is not a fresh whole-project source rebuild or an
independent kernel implementation. The whole-paper goal remains active.
