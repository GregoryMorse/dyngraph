# R01 turn250: graph receiver fields and actual native evaluation points

Claim: sourceUfInsertionRestore_graphPointerFrame retains either selected succ
or pred reference through the complete normal restore helper. No owner premise
is needed for this helper frame: native attributes cannot alias arrays or
dictionaries, and named lp/parent/rank/loop writes retain succ and pred.
sourceUfReject_dryEscape_graphReceiverBinding derives the selected graph
reference at registered, inserted, probed and final states from its BEFORE
read. Its existential witnesses expose the actual dry/cleanup/helper/return
runs and their intermediate receiver reads. No unchanged after-state is assumed.

Original domain: maintained backend and predecessor registry, self native
attribute read and private ownership token != 0, native integer successor and
predecessor rows and x/y reads, actual preamble, native candidate edge edit,
DFS and normal dry ESCAPE rejection. Actual original graph membership guards
imply fixed registration is empty and registered equals captured. Native set
frames, the DFS observer frame and named-field dry/helper/tail frames derive
the remaining reads. Arbitrary receiver aliasing is permitted by these frames.

sourceCallerEdge_graphReceiverEvaluations binds self.succ before the first
native add, the actual successor subscript/add, then self.pred at the intermediate
heap before the actual predecessor subscript/add. The intermediate pred read
follows from the first native set frame, not an AFTER premise.
sourceUfRejectCleanup_graphReceiverEvaluations similarly exposes independent
conditional successor/predecessor discard runs and intermediate pred read.
Reads are available even for skipped guards; this does not assert evaluation
of a skipped expression. Both possible guard booleans are preserved.

Acceptance: four named finite clauses passed Lean4.35.0-rc3, one compiled module
and 361 exact cache hits. The first failed attempt had one unspecified cleanup
intermediate heap placeholder, fixed by explicitly binding the source state.
No runtime constructor, prepared/original source, checker or cap changed.
The unchanged finite exact AST/hash leaf passes. Recursive prefix binding still
has its preserved 256MiB failure; the focused manifest does not clear that gate.

Finite gap: compose both selected graph fields together on the SAME actual
rejection constructor, applying candidate/cleanup evaluation lemmas there;
then derive the actual DFS arguments and chronological constructor/history
reads. The current single-field existential results are not asserted to share
arbitrarily chosen intermediate witnesses. Next exact root:
sourceUfReject_dryEscape_actualReceiverCalls, by cases on rejection, preserving
both fields in parallel and applying the existing native evaluation lemmas.

Whole D3 remains partial: dfs.py non-adopting insertion and non-tree deletion
preserve all jungle/tree/interval/reverse fields. These prepared caller lemmas
close receiver clauses on one UF ESCAPE path only. Constructor/legal-history
current reads, forest coverage/role71, scratch separation, early rejection and
fallback/rebuild, Jungle/clock/current node layout remain open. D1/D2, accepted
repair/caller, totality and physical/cost tasks are separate. Both papers and
Goal incomplete/active; correction prepared_unapplied and
 general_restoration_proved=false. Originals, audited witness and guards retained.
