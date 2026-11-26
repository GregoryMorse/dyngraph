# S04 certificate records and cell-map word clients

Necessary dependencies of `LEX:thm:complexity`, `LEX:complexity:probability`,
`LEX:prop:verify` and reclamation/recording clauses. Targets are the actual
`PaperRecordingStep.fork`, `replaceData`, `certificatePop` and
`CertificateCellMap.hitMap` / `popMap` operations.

1. Give all certificate-node variants a fixed seven-word encoding; prove
   decoding, bounded fields and empty/read/write representation. Use ordinary
   tagged word keys and the accepted dynamic dictionary, never function-valued
   payloads or an assumed constant-time whole-record callback.
2. Execute source-order reads/writes for fork, replacement and certificate
   pop; derive source states, counters, numeric closure and complete meters.
   Derive fresh-counter word bounds from numeric inputs, not a desired next
   invariant. Preserve all disjoint dictionary fields.
3. Realize the actual cell-map read/write/hit/pop with bounded word values
   and exact output, including absent values and both pop branches. Prove
   disjointness with node fields and the existing member/outer fields.
4. Derive complete retained-seed constant word means for these SAME clients
   on the explicit numeric domain. No total-cost, trace or next-state contract.
5. Strict source/type/axiom/fresh imported-kernel acceptance under Lean
   4.35.0-rc3, unchanged guards and a six-submission approach limit. Preserve
   first/final code-only freezes and intermediate source recovery; retire caches.

Full machine/recording/search/tree/graph/registration/cache composition,
global finite-history word/record bounds, simultaneous modeled space,
component accounting, ordinary BFS S05-S07 and final S08 retain their existing
exits. No Python/interpreter/compiler/ABI/packaging/host-allocation gate.

Acceptance: [attempt 04](evidence/certificateword_04/result.json), strict compilation, exact full types/allowed axioms and fresh imported-kernel replay of 504 source-bound modules / 2,791 declarations, including 46 new declarations. First/final code-only freezes and intermediate source recovery are preserved. The six exact whole-claim closures are unchanged.
