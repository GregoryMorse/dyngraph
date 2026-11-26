# Constructed RAM/ROM/CPU and resident dictionary History

Lean `leanprover/lean4:v4.35.0-rc3` checked **18 new statements in 5 connected modules**. The incremental development contains 1289 named statements / 327 named modules / 1082 dependency modules. This milestone concerns the word-hash dictionary backend; the graph-update runtime theorem remains separate.

| Completed obligation | Statements |
| --- | --- |
| Pointwise resident input encoding and zero scratch/PC typed RAM | 4 |
| Original ROM image/directory and derived initial core/Cache/control/ownership | 5 |
| Constructed85-word CPU bank and derived Result/Ready/Valid | 4 |
| Actual initialized History from constructed RAM/ROM/CPU | 2 |
| Constructed empty physical stack/source input and resident-input History | 3 |

The construction explicitly encodes the resident input heap and registers, zero scratch and PC, original ROM image and directory, control and owned fields, and 85 CPU register words. It derives the initial bank, core, control, ROM Cache, OwnedRep, Ready and Valid relations. A canonical empty physical stack and source input are constructed. The actual initializer and repeated updates then match the frame and heap outside the stack in InteriorHistory.start and PhysicalHistory.start. The resident API has no supplied initial CPU bank, ROM Cache, physical stack representation or initialized Sound hypothesis. Original word width, Layout, limit size and stack budget assumptions remain.

This is a deterministic semantic representation constructor from resident input data. Pointwise input memory encoding does not prove the execution cost of a finite graph loader; the original pure RAM writes do not establish literal CPU construction cost or allocated space. No new selected-runtime bound is claimed. Graph loading, construction costs, stored controller and source ownership, whole-History cost, host observations and decoding, packaging, dispatch, source construction, expected graph time and simultaneous RAM remain open. Python, manuscripts and performance tables are unchanged.

Remaining obligations:

- Connect the graph to the resident-input heap encoding and prove its actual loading/construction costs.
- Finish whole-History cost and finite stored controller/code/source ownership;count host dispatch,RAM observations/decoding,packaging and source construction.
- Prove allocation,lifetimes and simultaneous allocated RAM,including initial input/ROM/CPU construction.
- Close graph expected time and ordinary BFS.
- Reconcile both corrected manuscript claim ledgers and regenerate performance tables if implementation changes.
- Run fresh whole-source/imported-kernel audit and reproducible CI;prepare public artifact,referee and Palomar submission.

[Itemized ledger and exact evidence hashes](R11_constructed_start_progress_915.json).
