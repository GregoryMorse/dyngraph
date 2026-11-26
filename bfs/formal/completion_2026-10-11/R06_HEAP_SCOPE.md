# Direct shared-heap lookup and put

The executable procedures in this endpoint read a finite-word-addressed heap
and update it with point stores. They retain finite-word initialized-head and
live-entry counters. Array slices and bank views occur in the proof relation;
the mutation/lookup procedures do not construct those views.

| Execution obligation | Checked endpoint |
| --- | --- |
| One heap store matches one slice update; other slices unchanged | `WordHashHeapSlices.slice_write`, `slice_frame` |
| Four bank windows fit and are separate | `WordHashHeapFields.field_end`, `fields_separate`, `configured_end` |
| Guarded loads and all field-store branches match functional arrays | `WordHashHeapFields.read_refinement`, `store_window` |
| Lazy head read, fresh initialization, overwrite/full/invalid write branches | `WordHashHeapHeads.read_refinement`, `fresh_refinement`, `write_refinement` |
| Actual packed loader and packet loop | `WordHashHeapBank.load_refinement`, `lookup_refinement`, `query` |
| Whole-bank packed stores and head writes, including untouched fields | `WordHashHeapBank.write_record_refinement`, `write_head_refinement` |
| Actual append, insertion, overwrite and put | `WordHashHeapPut.append_refinement`, `add_refinement`, `overwrite_refinement`, `put_refinement` |
| Admitted put derives future representation and every subsequent heap query | `WordHashHeapPut.put_correct` |

The finite-address premise is `start+7*capacity <= 2^width`. For an arena lane,
`configured_end` derives it from `capacity <= limit` and the existing arena
configuration bound. Non-aliasing is proved from these inequalities. Guarded
reads reproduce zero outside their field, so arbitrary stale directory and
owner contents retain the reference behavior. Head writes preserve packed
data; packed stores preserve all heads. The bank view agrees with the arena
heap image (`arena_image`).

`put_refinement` covers the operation's overwrite, insertion and rejection
branches. `put_correct` additionally assumes the old representation and the
existing admission condition: key already present or available capacity. It
derives an actual successful heap result, its new representation, and all
subsequent lookup answers. It assumes no future representation. It is not a
theorem that put always succeeds on a full dictionary.

The heap is a functional RAM memory model. This endpoint is not a complete
word-instruction cost trace, CPython refinement, or physical resident-memory
measurement. Erase and compaction, both-bank migration, scheduled edits and
repeated arena-backed controller execution remain to be composed with this
heap and its ownership invariants. Graph-derived lane/word limits, actual
hash computation and probability inputs, full primitive/expected work,
simultaneous execution peak, and final whole-source/CI verification remain
open. R06 and whole-paper verification remain unfinished.
