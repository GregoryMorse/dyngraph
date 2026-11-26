# Executed structured word programs: fields and lazy heads

`WordHashWordProgram.run` returns the executed machine state and its work
together. It evaluates finite-word expressions, tests, register assignments,
heap stores, sequencing and branches. `work_bound` derives a syntax bound by
induction on the program. There is no assumed constant-time dictionary or
supplied total-cost field.

| Procedure | Heap/state refinement | Work bound |
| --- | --- | --- |
| Bank-field read | `WordHashWordFields.read_refinement` | 15 |
| Bank-field store | `WordHashWordFields.store_refinement` | 15 |
| Lazy-head membership | `WordHashWordHeads.marked_refinement` | 48 |
| Lazy-head read | `head_read_refinement` | 64 |
| Fresh head initialization | `WordHashWordHeadWrite.fresh_refinement` | 56 |
| Head write, all branches | `write_refinement` | 128 |

These bounds concern the same `run` and code definitions as the refinement
results. Field code executes the span guard and address arithmetic. Head code
composes those field programs, directory/owner checks, value access, all three
initialization stores and the counter update. Invalid keys and full-table
branches are included. Scratch-register changes are explicit in machine
refinement; head read preserves the heap, and head write returns exactly the
existing procedure's heap and initialized-count result.

The constants bound `run` given its packet and word context. Caller-side
context/packet construction, hash construction and invocation are not included
in these local constants and must be accounted for in full composition.

The field premises are `start+7*cap < 2^width` and `5 < 2^width`. They derive
all address no-wrap facts. Capacity, start and counts are word metadata in the
execution context, not uncharged arithmetic expressions hidden inside a load.

The units are defined as follows: an immediate, register or metadata read,
word add/multiply, heap load, register write, store or comparison costs one;
truncating subtraction costs two. Branch, sequence and skip control each
contribute one. Expression and test work come from their executed trees.
This differs in constants from the older scalar-language model and is not
the literal unit of the earlier `16s+8e` fringe charge.

This is structured word RAM code with bounded static expression trees, not
a flat instruction image, compiler-generated machine code or latency
measurement. The controller still calls equivalent higher-level heap
functions; whole-program replacement/cost composition remains outstanding.
Complete scratch/call/transient space is not proved by these work bounds.
Packed records, lookup/unlink loops, dictionary operations, migration and
arena-controller work, concrete hash/probability and graph admission, complete
expected update time, simultaneous execution/allocator peak and reclamation,
global whole-update/Python refinement, and final whole-source/CI verification
remain open. R06 and whole-paper verification remain unfinished.
