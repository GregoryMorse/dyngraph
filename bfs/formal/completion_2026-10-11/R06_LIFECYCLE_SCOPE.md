# Birth and metadata installation in the current pipeline

`WordHashInteriorStepCost.executeRaw` now calls
`WordHashInteriorLifecycle.birthRaw` and `installRaw`. It threads each actual
returned state into the next procedure and into `protectedCoreRaw`.
`WordHashInteriorHistoryCost.runRaw` calls this Step; initialized entry still
uses the separately checked explicit initializer.

Birth detection loads five input words (current tag/source and prepared
tag/destination/source), executes register comparisons, and returns the selected
lane before restoring the caller register words. Metadata installation executes
lifted `metadataCode` after loading the current frame and parameter words. Its
returned frame is also extracted before restoration. Both procedures preserve
the caller store and logical stack suffix; the auxiliary saved-address scratch
cell may change. Their bodies do not invoke the old functional birth/install
helpers. Those helpers appear only in the refinement theorems.

The checked selected costs are at most 1067 for birth, 1116 for its metadata
subprocedure, and 1120 for installation including option dispatch. Each complete
procedure is at most 1024 times its SAME concrete ABI reference charge. Step's
factor 16384 and initialized History's factor 32768 remain unchanged. The
selected finite-product mean remains `32768 * (62 + 3290994 * N)` for fixed word
edits and independent uniform raw draws, under existing width/capacity premises.
This is not a suffix-sensitive expected per-update graph-runtime theorem.

The accepted receipt `R06_lifecycle_lowering_audit_receipt.json` identifies exact
current sources, 447 theorem checks over 17 freshly compiled component modules,
the source-pinned dependency closure, allowed-axiom audit, and fresh combined
kernel replay including imports. It does not assert a fresh whole-project
source build or register a new global declaration inventory.

All identified producer/preparation/birth/metadata/initialized-entry logical word
boundaries are now composed in this backend. Static template materialization and
normalization to the paper's primitives, physical stack/RAM ownership and peak,
graph-client admissions and full expected update time remain required. The
ordinary-BFS, manuscript, full-source/CI and submission gates remain open. Python
and performance tables are unchanged by this formal-model revision.
