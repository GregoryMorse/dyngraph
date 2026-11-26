# Next bounded S03 card: initialization and every update entry

Claim anchors: `LEX:thm:complexity`, `LEX:thm:correct`,
`LEX:extra:mixed_sequences`, `LEX:extra:child_index`, `LEX:extra:cache`.
This is the remaining all-entry client-operation composition within existing
S03.cost/maintenance. It is not a new backend or host-runtime requirement.

## Exact deliverables

1. Cost the actual automatic initializer selected by `PaperLexCore.create`
   and `PaperCachedInitialize.create`. Reuse indexed seeding, automatic suffix
   search, recording extraction and closed pointer/rank clients. Derive exact
   output equality and the full initial cached model with O(n+m+1) word/request
   volume. A supplied valid order must not replace automatic initialization.
2. Cost the real stored isolated registration, both root-only and cached-cell
   cases, including member/outer links, node/cell/done maps, count installation
   and unchanged outer graph fields. Compose indexed membership and two-endpoint
   preparation. Derive O(1) client volume per new label and equality with
   `PaperStoredRegistration.grow` / `PaperEndpointRegistration.prepare`.
3. Compose inert/active dispatch with the accepted `PaperActiveCache.update`.
   Execute actual arc-status/position probes. Inert updates have constant client
   work; active updates have O(s+D_out,new+D_in,new) client work. Produce the
   same result as `PaperGrowingSequence.arcStep`, with full new graph/cache
   correctness. Do not rescan ghost order/universe witnesses to choose an arm.
4. Make the mathematical graph/adjacency edit interface explicit. Prove row,
   arc-status and successor/predecessor maintenance laws for the selected
   indexed graph representation, paying every operation. Current semantic
   adjacency laws alone are not a free graph-copy/time contract.
5. Compose initialization, registration and arbitrary finite valid edit streams
   into one same-result correctness and client-volume statement. No next-state,
   desired suffix/deletion order, terminating run, total-cost or scan-multiplicity
   contract may be supplied by a caller.

## Economic execution and acceptance

At most six audit submissions for the unchanged approach. Inspect each terminal
diagnostic before editing; preserve exact failed source bytes. Reuse existing
proofs and source-bound accepted dependencies. Do not reopen static recording,
stored certificate composition, active tree/boundary/cache maintenance or
growing-history semantic correctness. Split files before 9,000 lines, with
10,000 a strict physical-line cap including audits and unused modules.

Acceptance requires Lean 4.35.0-rc3 strict compilation, exact source/type binding,
allowed-axiom audit and fresh imported-kernel replay including audit roots.
Use the existing local process-tree guard and isolated authorized .111/.78
audit with at most 8 GB aggregate RAM and no swap. Retain first/final code-only
source freezes and changed-source snapshots, not repeated build/result bundles.

## Exit and following work

The exit is a complete all-entry **client-operation** theorem for the actual
growing pipeline. It must explicitly retain S04 dictionary expectation,
finite-history word/address ranges and modeled simultaneous-space exclusions.
Those are the next mathematical exits, not discharged by request counts or
live certificate size. Inactive stored records require reclamation or a bound.
Corrected component discovery/registry/rebuilding remains a separate S02 exit;
ordinary BFS S05-S07 and final whole-required-source S08 remain in the ledger.
No Python syntax/interpreter, ABI, compiler output, packaging or host allocator
proof is authorized or needed for these deliverables.

## Accepted delivery

The [final receipt](evidence/allentryfinal_01/result.json) covers 443 source-bound
modules and 2,395 declarations, including all 55 new declarations in nine modules.
The [six-attempt review](ALL_ENTRY_SIX_ATTEMPT_REVIEW.json) preserves every failure
and bounds a single mechanical finalization to one scalar proof-line change.
The final validator checks that exact delta; no statements, programs, source
guards or audit-driver safeguards changed in that finalization. The
[statement/model map](ALL_ENTRY_MODEL.md) enumerates the resulting initializer,
registration, entry, graph and finite-history theorems. Expected dictionary
time and modeled space remain in the [S04 card](EXPECTATION_SPACE_CARD.md).
