# Executed and counted startup in the actual dictionary History

Lean `leanprover/lean4:v4.35.0-rc3` checked **28 new statements in 7 connected modules**. The incremental development contains 1317 named statements / 334 named modules / 1089 dependency modules. This milestone concerns the word-hash dictionary backend; full graph-update runtime and space remain separate obligations.

| Completed obligation | Statements |
| --- | --- |
| Finite repeated metadata program,full-state loop equivalence and source nodes | 6 |
| Actual metadata/primitive loader programs and exact instruction count | 4 |
| Original ROM and directory execution,preservation,Cache and exact charge | 5 |
| Literal RAM-write programs and exact three-operation count per word | 4 |
| Source view from executed metadata and complete counted CPU startup | 7 |
| Actual counted startup composed directly into initialized resident History | 2 |

The metadata program repeats the original word-operation body at the known input bit width and is proved equal to the original loop in full final state. The program computes the base and mask by executed word operations. Actual loader programs install the original ROM and directory. The source view is built from that executed metadata state; all 85 CPU register words are installed by literal/memory programs. Bank, control, Cache, ownership, Ready and Valid follow from execution. The actual initialized history consumes this starting state directly, with final frame and outside-stack heap matching both original history starts. Its semantics and startup count are proved together, with no supplied starting representation, initialized Sound or desired outcome/cost contract.

For input bit width d and original native ROM length N, the selected executed startup count is exactly **5*d + 30*N + 752**: 5*d+7 metadata operations, 30*N+490 ROM/directory operations and 255 primitive operations for 85 CPU words. The counted units are the existing metadata and primitive events; protected-register reads/captures count as word moves and saturating subtraction counts its two primitive events. The runtime executes state-only programs rather than their cost writers.

The primitive metadata AST has exactly **10*d+13 nodes**. The repetition is therefore not claimed to have constant source size. This node count covers that primitive metadata program, not all initializer source or RAM allocation. Graph loading, source/AST construction, host observations and decoding, packaging, dispatch, stored outer controller/code ownership, whole-History and expected graph time, allocation/lifetimes and simultaneous RAM remain open. The startup count is not a total initialization-latency claim. Python, manuscripts and performance tables are unchanged.

Remaining obligations:

- Connect the graph to the resident-input heap and prove graph loading and source/AST construction costs.
- Finish whole-History cost and finite stored outer controller/code/source ownership,including host observations,decoding,packaging and dispatch.
- Prove allocation,lifetimes and simultaneous allocated RAM,including startup code and input construction.
- Close graph expected time and ordinary BFS.
- Reconcile both corrected manuscript claim ledgers and regenerate performance tables if implementation changes.
- Run fresh whole-source/imported-kernel audit and reproducible CI;prepare public artifact,referee and Palomar submission.

[Itemized ledger and exact evidence hashes](R11_costed_start_progress_921.json).
