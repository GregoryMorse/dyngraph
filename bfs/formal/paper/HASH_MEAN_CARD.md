# S04: concrete retained-seed dictionary means

Claim anchors: `LEX:thm:complexity`, `LEX:complexity:probability` and
`LEX:prop:verify`. This is a necessary S04.expectation dependency, not a new
backend/ABI/host-runtime gate or a whole expected-update-time closure.

## Exact target and computational model

Prove the actual low-word multiply-shift family's finite collision bound and
instantiate it for concrete separate-chaining get/put/erase clients. Hash keys
are finite words. Head-array access, node-field access, low-word multiplication
and logical right shift are explicit standard word-RAM operations. Chain walks,
copies, head clearing and every control step are charged. Global address/word
layout and modeled peak space remain separate S01/S04 obligations.

The seed is chosen uniformly once from all odd multipliers, then retained for
the entire fixed-capacity history. Requests are a fixed read/edit stream,
independent of the hidden seed; semantic answers may determine later logical
requests only through the proved seed-independent dictionary semantics.
The theorem is an unconditioned finite uniform mean, not a bound conditioned
on a seed-revealing timing history or an adaptive timing adversary.

Every old semantic record set is duplicate-free and word-bounded. Those
properties are preserved by the actual edits. The fixed-capacity input domain
requires every computed semantic set to have size at most the head-array
capacity. This is a numerical load domain, not an expected-cost or next-state
correctness premise. Dynamic growth/shrink scheduling must instantiate it in
the full paper pipeline and is explicitly still open.

Acceptance must establish the factor-two pair collision count, expected chain
length at most 3 under load at most 1, a complete single-request mean, and an
actual finite history mean using the SAME retained seed. Also pay the real
initial head clearing, yielding O(capacity+requests), rather than silently
starting with a free table. Derive dictionary results and invariants from the
executed procedures; no desired mean bound is a caller structure field.

## Reuse and acceptance

`HASH_MATH_EXTRACTION.json` records the exact original number-theory sources,
selected declarations, namespace/import changes and excluded backend-only
clients. The original sources and all old receipts remain unchanged.
All extracted modules require a fresh audit. Reusing pure arithmetic does not
require the former 231-module word-bank/backend import closure.

Use at most six submissions per unchanged approach. Preserve first/final
code-only source freezes and intermediate changed-source snapshots. Strictly
compile the entire current paper dependency closure under Lean 4.35.0-rc3,
audit every statement's allowed axioms and replay the imported kernel including
audit roots. Keep the existing local guard and .111 8 GB/no-swap service caps;
do not relax the driver, source-size rule or placeholder checks.

## Exact remaining exit after this component

Dynamic load/capacity maintenance and its per-call versus amortized cost;
the connection from the actual initialized LexBFS/verifier calls to the
word-encoded dictionary execution; finite-history words/addresses and modeled
simultaneous space; corrected component accounting; ordinary BFS S05-S07;
and final S08 reconciliation remain in the ledger. This component alone must
not set `full_expected_runtime_proved` or add a whole-claim closure.
