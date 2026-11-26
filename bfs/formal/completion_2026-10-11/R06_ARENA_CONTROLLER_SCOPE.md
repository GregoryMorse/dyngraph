# Initialized arena-backed controller histories

The controller now carries one addressed heap, its real claimed-capacity
registers, four bank count registers, and a single/active layout. Layout claims
refer to the arena's actual registers. The functions executed by preparation,
core edits and retirement use the same heap. Array views remain specification
projections.

| Obligation | Checked endpoint |
| --- | --- |
| Real release and counter movement during retirement | `WordHashArenaMode.normalize_view`, `normalize_owned` |
| Finite/disjoint bank windows derived from actual claims | `claimed_bound`, `lane_separation`, and `WordHashArenaCore.core_view` |
| Heap core matches reference state, reply and selected transfer count | `WordHashArenaCore.core_view` |
| Core preserves ownership and dictionary correctness | `core_owned`, `core_correct` |
| Successful reservation derives freshness, source preservation and initialization | `WordHashArenaEntry.enter_owned`, `enter_view`, `selected_prepare_view` |
| Preparation derives ownership, validity, density, editability and pre-erase margin | `WordHashArenaController.prepare_sound` |
| Actual step and arbitrary histories compose the procedures | `step_correct`, `step_success`, `history` |
| Initialization performs a real capacity-four reservation | `WordHashArenaInitialized.initial_correct` |
| All history guarantees instantiated from that initialization | `initialized_history` |
| Exact claimed-prefix accounting and returned-state bound | `owned_words`, `claimed_buffer_counter_bound` |

Initialization assumes `4 <= limit` and `14*limit+7 < 2^width`, and accepts
arbitrary initial heap contents. Selected entry reserves a vacant lane and
sets the new counters to zero; it does not clear or materialize buffer arrays.
Empty-source retirement releases its actual claim and moves the destination
counters into single mode. The core invokes the checked heap put, erase and
four-transfer schedule directly.

Requests still provide a capacity and a hash function, not raw buffers or a
future representation. Missing/mismatched requests and failed capacity,
address or vacancy checks are explicit rejections. The history theorem uses
an independent replay of actual success flags and derives invariants at each
successive returned state. It does not assume admission of every graph
update. Hash generation and graph-valid admission remain to be proved.

The claimed bank prefixes plus two capacity registers equal the represented
bank buffer lengths plus two. Adding the four bank counters yields
`64*(live+2)+6` words at returned states. This count excludes layout/hash
descriptors and unused lane address ranges. It is not a physical resident-byte
measurement or a simultaneous execution-peak theorem.

The next obligations are complete instruction lowering and primitive/expected
work, concrete hash/randomness and graph-domain admission, transient execution
and allocator space (including unwind frames and reclamation semantics),
global whole-update/Python refinement, and final whole-source/CI verification.
The selected transfer-call bound is not total work. R06 and whole-paper
verification remain unfinished.
