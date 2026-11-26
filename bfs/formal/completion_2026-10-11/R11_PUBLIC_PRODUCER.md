# Complete actual selector, candidate and producer

Lean `leanprover/lean4:v4.35.0-rc3` checked **48 new statements in 18 connected modules**. The incremental development contains 1154 named statements / 277 named modules / 1032 dependency modules.

| Completed obligation | Statements |
| --- | --- |
| All original arithmetic operations and finite arithmetic lists | 10 |
| Actual RAM source-word decoding and pair guards | 7 |
| Every decision branch and original selector code | 4 |
| General protected Option stack and complete selector | 5 |
| All candidate instructions, validity tests and both compute branches | 7 |
| Actual candidate field reads and protected complete candidate | 8 |
| Optional candidate dispatch, complete producer and original PhysicalProducer.start consequence | 7 |

The producer now executes the original protected selector and candidate, including every arithmetic/decision branch, both candidate-validity paths, and reads of the actual RAM flag/bits/salt/capacity. The complete producer derives its returned Option Made from execution. A direct stored-memory and returned-value theorem matches the original PhysicalProducer.start; the desired candidate is not supplied as a premise. All intermediate Valid proofs follow from execution under the original initial full-bank/control/Cache/OwnedRep and word-width hypotheses.

This closes the selector/candidate/producer part of the frontend. The preparation/ready procedure after the producer still has to turn its result into the next frame. Complete Step/initialized History and initial graph-to-bank construction remain open.

Selected source-program charges: arithmetic at most 192 per operation; source program 40; pair guard 117; candidate guard 234; candidate computation 1962; candidate view 237; candidate result 2199; protected stack 448 per original instruction. Complete producer sums the original stack lengths, decision charge, checked frame normalization and producer-prefix charges. Host RAM observations/word decoding, Boolean/Option packaging and dispatch, source construction, allocation/lifetimes and latency are outside these selected counts. These are not whole-runtime bounds. Python, manuscripts and performance tables are unchanged. Fresh whole-source/imported-kernel and whole-paper audits remain required.

Remaining obligations:

- Compose the actual preparation/ready frontend after this complete ProducerStart, then join checked dispatch into complete Step/initialized History.
- Construct the initial graph-to-physical bank and Cache with reachable representation.
- Finish finite stored controller/code/source ownership and count host dispatch, RAM word observation/decoding and Boolean/Option packaging and source construction.
- Prove allocation, lifetimes and simultaneous allocated RAM.
- Close graph expected time, ordinary BFS and both corrected manuscript claim ledgers.
- Run fresh whole-source/imported-kernel audit and reproducible CI; prepare public artifact, referee and Palomar submission.

[Itemized ledger and exact evidence hashes](R11_producer_progress_899.json).
