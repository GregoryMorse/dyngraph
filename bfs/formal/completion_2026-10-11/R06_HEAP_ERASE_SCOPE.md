# Shared-heap erase, migration and scheduled edits

This endpoint extends direct heap lookup/put to the remaining bank mutation
and dual-bank schedule. Views remain proof projections; the executed
procedures use heap loads/stores and count registers.

| Obligation | Checked endpoint |
| --- | --- |
| Recursive unlink returns the same pointer and complete bank, for all branches/fuel | `WordHashHeapUnlink.unlink_refinement`, `chain_refinement` |
| Last deletion, interior compaction and public erase match existing complete procedures | `WordHashHeapErase.drop_refinement`, `relocate_refinement`, `erase_refinement` |
| Old representation derives new representation, all heap query answers, exact count | `WordHashHeapErase.erase_correct`, `erase_count` |
| Actual mutations preserve every address outside their bank | `WordHashHeapFrame.put_frame`, `erase_frame`, and primitive/composition frame lemmas |
| Disjoint bank's complete image remains unchanged | `WordHashHeapFrame.other_bank_image` |
| One-heap transfer composes destination put and source erase | `WordHashHeapMigration.transfer_refinement` |
| Bounded migration derives both representations, union, exact counts and transfer calls | `WordHashHeapMigration.run_refinement`, `batch_correct` |
| Dual-bank user edits and four-transfer schedule match existing procedures | `WordHashHeapSchedule.put_refinement`, `erase_refinement`, `scheduled_put_refinement`, `scheduled_erase_refinement` |
| Scheduled edits derive both representations, dictionary effects and maintained slack | `WordHashHeapSchedule.scheduled_put_correct`, `scheduled_erase_correct` |

The dual state contains **one shared heap**, with separate initialized-head and
live-entry registers for the two banks. After destination put, source erase
reads the updated heap. Outside-bank preservation derives the unchanged
source view after put and the unchanged destination view after erase. This
avoids treating two independent memories as a shared-heap implementation.

The address premises require both bank windows to fit the finite word range
and to be disjoint. Whole-bank erase refinement covers null/missing loads,
fuel exhaustion, misses, last-entry deletion and relocation. Existing dense
representation correctness therefore supplies the tail invariant and future
representation; they are not new assumptions. Scheduled correctness uses
the old dual representation and the existing source/slack conditions.

The call counts are **selected transfer counts**, not complete primitive work
or runtime. These functional RAM procedures are not yet lowered to a complete
word-instruction cost trace. Arena-backed single/dual mode control, actual
reservation/release and repeated controller histories with ownership remain
to be composed. Graph-derived lane/word limits, concrete hashing/probability,
complete primitive/expected work, simultaneous execution peak, global
whole-update/Python refinement, and final whole-source/CI verification remain
open. R06 and whole-paper verification remain unfinished.
