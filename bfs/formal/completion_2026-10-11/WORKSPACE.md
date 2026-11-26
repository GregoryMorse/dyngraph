# Current BFS proof workspace

Use [the delivery queue](../../PROOF_ROUND_QUEUE.md) and
[the exact completion ledger](../../COMPLETION_LEDGER.json).

- Supporting accepted source: `CURRENT_PUBLIC_SOURCE.json`, checkpoint 1020 (B1).
- Supporting, unaccepted draft: `C02_preparation_drafts_2026-11-05/` (B2).
- Current paper scope and delivery status: `../../PAPER_PROOF_SCOPE.json` and
  `../../COMPLETION_LEDGER.json`. The old controller cards remain historical.
- The user resumed the mathematical paper-proof goal on 2026-11-13. Current
  graph work is in `../paper/`; historical backend agents remain stopped.

Scope correction, 2026-11-09: the B2/controller work and the old handoff's
execution-card fields are historical supporting material. They are not current
paper-completion prerequisites. Follow `../../PAPER_PROOF_SCOPE.json` and
`../../PROOF_ROUND_QUEUE.md`; the next mathematical endpoint is `S01.model`.
The scope correction does not launch or resume a proof process.

Historical verification runs and repeated archives are preserved in Git, with
their exact original paths and hashes in the
[history index and recovery instructions](../history/README.md).
The read-only history adapter lets existing verification tools read that
evidence without restoring gigabytes of old working copies. Every Lean source
and current draft remains on disk. Neither entire paper is fully verified.
