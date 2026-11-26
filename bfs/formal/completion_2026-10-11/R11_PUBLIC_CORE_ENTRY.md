# Complete actual CPU entry and physical Core

Lean `leanprover/lean4:v4.35.0-rc3` checked **38 new statements in 12 connected modules**. The incremental development contains 1067 named statements / 241 named modules / 996 dependency modules.

| Completed obligation | Statements |
| --- | --- |
| Actual input-read and four-counter code lowering | 7 |
| Complete limit/input/copy/counter boot code and RAM execution | 9 |
| Counter reinitialization from the actual current frame | 5 |
| Exact partial capture of 15 frame words, preserving saved packet/argument inputs | 8 |
| Original normalization reference/input alignment and complete actual entry | 6 |
| Complete PhysicalCore.execute composition and selected operation cost | 3 |

The initial path now saves the real limit, reads 29 actual input words, copies them into owned words, and initializes four migration counters from the actual current frame. Normalization then refreshes only the 15 frame words and heap, preserving saved packet and argument inputs exactly as the original procedure requires. A second counter initialization reads the normalized current frame. The complete Core theorem derives ControlRep, OwnedRep, Current and every next Valid from execution; these are no longer initial input contracts of complete Core.

Complete Core proves the original PhysicalCore.execute core, frame, heap, acceptance and saved input, with the sum of actual selected primitive charges. Initial hypotheses are full CPU bank/CoreRep/Cache and the original word-width condition. Initial graph-to-physical bank/Cache construction remains open.

Selected bounds: boot 1864; partial frame capture 840; counter initialization 192; normalization suffix A+2992; complete entry A+4856 plus the checked body charge. A is the existing native-call allowance. Host dispatch, source construction, allocation/lifetimes and latency are outside these literal counts. Python, manuscripts and performance tables are unchanged. Fresh whole-source/imported-kernel and complete-paper audits remain required.

Remaining obligations:

- Compose complete actual physical Core into Step/initialized History.
- Construct the initial graph-to-physical bank and Cache with reachable representation.
- Finish finite stored controller/code/source ownership and count host dispatch, Boolean packaging and source construction.
- Prove allocation, lifetimes and simultaneous allocated RAM.
- Close graph expected time, ordinary BFS and both corrected manuscript claim ledgers.
- Run fresh whole-source/imported-kernel audit and reproducible CI; prepare public artifact, referee and Palomar submission.

[Itemized ledger and exact evidence hashes](R11_core_entry_progress_890.json).
