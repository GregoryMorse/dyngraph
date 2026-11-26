# Complete actual frame preparation

This milestone concerns the word-hash dictionary backend. The full graph-update runtime theorem remains a separate obligation.

Lean `leanprover/lean4:v4.35.0-rc3` checked **54 new statements in 18 connected modules**. The incremental development contains 1208 named statements / 295 named modules / 1050 dependency modules.

| Completed obligation | Statements |
| --- | --- |
| General actual field reads and all 15 frame fields | 4 |
| Current-frame plans, original load/caller and returned actual frame | 10 |
| Computed-product comparison and every preparation test | 11 |
| All preparation instructions/decisions, target choice and input loading | 8 |
| Reservation decisions, four actual context fields and optional reservation | 6 |
| All finish/refusal/mismatch/no-supply/migrating branches and normalization | 12 |
| Complete protected preparation and original PhysicalPreparation.prepare consequence | 3 |

The actual preparation reads all 15 frame words and all four reservation-context words, executes the original current-frame entered/metadata plans and load/caller, and checks occupancy against the computed product. It retains every growth, shrinkage, reservation, mismatch, no-supply, refusal and migrating path. Normalization and protected save/restore compose into the exact original PhysicalPreparation.prepare. Its stored memory and returned Option Frame are both proved from execution; the desired next frame is not supplied as a premise. All intermediate observations and Valid proofs follow from the original initial full-bank/control/Cache/OwnedRep and word-width hypotheses.

The next remaining frontend stage is birth, metadata installation and ready resume. It must be composed with the producer and preparation, followed by ready capture/frontend and the checked accepted/rejected dispatch. Complete Step/initialized History and initial graph-to-bank construction remain open.

Selected source-program charges: 600 for all frame reads; A+1960 for current-frame load/caller; A+2560 including returned-frame reads; 197 for a computed-product guard; 576 for input loading; 160 for all context reads; 448 per original protected stack instruction. Complete preparation adds the original static decision maxima and checked subprocedure charges. Host RAM observations/word decoding, frame/Context/Option packaging and dispatch, source construction, allocation/lifetimes and latency remain outside these counts. These are not complete runtime bounds. Python, manuscripts and performance tables are unchanged. Fresh whole-source/imported-kernel and whole-paper audits remain required.

Remaining obligations:

- Compose actual birth/metadata/install and ready resume after complete preparation, then ready capture/frontend and checked dispatch into complete Step/initialized History.
- Construct the initial graph-to-physical bank and Cache with reachable representation.
- Finish finite stored controller/code/source ownership and count host dispatch, RAM word observations/decoding, frame/Context/Option packaging and source construction.
- Prove allocation, lifetimes and simultaneous allocated RAM.
- Close graph expected time, ordinary BFS and both corrected manuscript claim ledgers.
- Run fresh whole-source/imported-kernel audit and reproducible CI; prepare public artifact, referee and Palomar submission.

[Itemized ledger and exact evidence hashes](R11_frame_preparation_progress_903.json).
