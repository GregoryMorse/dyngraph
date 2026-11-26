# Stored row traversal and queries

Necessary dependencies of `LEX:thm:complexity`, `LEX:complexity:probability`
and `LEX:extra:child_index`, inside the existing D1/S03/S04 packet. Entry:
`rowwords_06`, 579 source-bound modules / 3,103 declarations. Preserve every
entry module byte and all seven exact whole-claim closures.

Implement stored traversal with real head/count dictionary replies and native
record next/payload loads. Reuse the actual bounded cursor/filter procedures;
row lists remain proof indices and are never executable arguments. Prove the
exact source row, derived visit/word bounds, all touched-address/value domains,
read-only dictionary/native state, and the SAME retained-seed expected bound
linear in returned degree. Also realize membership, size, first and last
queries, and join edit-then-read on the same updated native/dictionary state.
The joined bound must use the updated row degree, not the old degree or a
caller-supplied scan/multiplicity contract. Old linked-row invariants supply
termination and the actual cached-count stopping bound.

Native state is the existing pointer/record RAM, not a copied heap or a value
packed in a dictionary word. Global finite-history word/address domains,
simultaneous memory lifetimes/reclamation, remaining tree/scalar/visited/done
clients, whole active/all-entry composition, corrected components, ordinary
BFS and S08 retain their existing exits. No host-runtime/backend gate is added.

Maximum six submissions of one approach. Use Lean 4.35.0-rc3 and unchanged
source/type/axiom/fresh imported-kernel checks, guarded local controls and the
authorized .111 audit with 8 GB/no swap. Keep first/final source-only freezes
and exact middle deltas; retire failed caches/metadata after verified recovery
and commit BFS-only work.

Accepted endpoint: [rowread 04](evidence/rowread_04/result.json),
583 source-bound modules / 3,119 audited declarations; 16 new declarations.
No whole-claim closure. See [the model](ROW_READ_MODEL.md) for exact limits.
