# Actual initialization and initialized dictionary History

Lean `leanprover/lean4:v4.35.0-rc3` checked **24 new statements in 10 connected modules**. The incremental development contains 1271 named statements / 322 named modules / 1077 dependency modules. This milestone concerns the word-hash dictionary backend; the full graph-update runtime theorem remains separate.

| Completed obligation | Statements |
| --- | --- |
| Actual initialization input,19-word ingress/caller and15-field returned frame | 8 |
| Original seed instructions,inner initialization and protected save/restore | 6 |
| Original return/capture,complete initializer and exact PhysicalInitialize.initial | 6 |
| Derived initialized Sound,stack/SP/heap and actual initialized History matching both starts | 4 |

The actual initializer executes the original plan with its salt read from RAM, all 29 incoming words, the 19 frame load operations and initialization caller, 15 actual frame reads, the original seed program, protected save and restore, 79 entry words and 15 return and capture words. Its stored memory matches PhysicalInitialize.initial. Its output frame, Sound invariant, stack prefix, stack pointer and heap outside the stack are derived from execution. That initialized state is passed directly to the actual repeated-update CPU history; its final frame and outside-stack heap match InteriorHistory.start and PhysicalHistory.start. No initialized Sound, desired next frame or desired cost is supplied.

The original initial CPU bank, control, ROM Cache, owned input and physical stack and layout representations, word width, limit size and stack budget remain hypotheses for this milestone. Check 911 derives the initialized Sound state. The [constructed-start follow-up](R11_PUBLIC_CONSTRUCTED_START.md) removes the initial CPU and physical stack representation hypotheses for its resident-input API. Loading the graph into that resident input and proving its construction costs remain open.

Selected source-operation bounds are 1392 for input preparation, A+1960 for load and caller, A+2560 including actual frame reads, 192 per original seed instruction, 448 per original protected stack instruction, 3525 for entry and A+3476 for return and capture. Host observations and decoding, packaging, dispatch, source construction, allocation, lifetimes and latency remain excluded. Whole-History cost, expected graph time, simultaneous RAM and final source, kernel, CI and paper gates remain open. Python, manuscripts and performance tables are unchanged.

Remaining obligations:

- Construct the actual graph-to-CPU bank/ROM Cache/physical-stack/layout starting state and instantiate the checked initializer.
- Finish whole-History cost and finite stored controller/code/source ownership;count host dispatch,RAM observations/decoding,packaging and source construction.
- Prove allocation,lifetimes and simultaneous allocated RAM.
- Close graph expected time and ordinary BFS.
- Reconcile both corrected manuscript claim ledgers and regenerate performance tables if implementation changes.
- Run fresh whole-source/imported-kernel audit and reproducible CI;prepare public artifact,referee and Palomar submission.

[Itemized ledger and exact evidence hashes](R11_initialized_history_progress_911.json).
