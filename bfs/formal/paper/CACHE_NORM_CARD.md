# Cached-leaf normalization in the paper word model

Necessary dependency of `LEX:thm:complexity`, `LEX:complexity:probability`
and `LEX:extra:cache`, within D1 of the existing S03/S04 packets. Entry:
`cachewalk_05` (571 source-bound modules, 3,068 declarations). Preserve all
entry module bytes and all seven existing exact claim closures.

Implement the actual reply-driven normalization: read the cached node; on a
zero-slot cell, preserve its parent/birth fields, replace its cell payload with
the fresh slot, erase cell-map slot zero, install the fresh slot-to-tip entry
and increment the slot counter. Other replies leave the state unchanged.
The redundant node erase immediately followed by replacement is fused, with
an equality proof to the existing mathematical collapse. No subtree scan,
desired next invariant or total complexity bound is an input contract.

Prove exact source state/answer, preservation of partition, visited/done stores
and unrelated dictionary keys, derived post-state word domains, and complete
word/request meters (at most 2,048 scalar words and 16 requests). Apply the
accepted retained-seed dictionary law to this SAME program. Instantiate old
allocation well-formedness from the existing certificate model, and combine
with the existing normalization history/cache correctness theorem. Fresh-slot
word margin and dictionary room are explicit local input domains; global
finite-history derivation and the middle active word-state bridge remain open.

No new major obligation or host-language/backend requirement. Maximum six
submissions of this approach; after six, document a substantive strategy
change. Accept only exact source-bound types, allowed axioms and fresh
imported-kernel replay in Lean 4.35.0-rc3. Use the guarded local controls and
the authorized .111 audit with 8 GB/no swap. Preserve first/final source-only
freezes and exact middle deltas, retire recoverable failed caches/metadata,
and commit BFS-only work.

Accepted delivery: [cachenorm 04](evidence/cachenorm_04/result.json),
575 source-bound modules / 3,077 declarations. All 571 prior modules are
byte-preserved. The nine original theorem statements and all new algorithm
definitions are unchanged across attempts. Fresh exact-type/axiom/imported-
kernel checks include all three audit roots. The fused install has exactly
704 words / nine requests; full normalization has at most 2,048 words / 16
requests and full retained-seed mean at most 8,388,608 times the sample count.
No whole-claim closure is added. Local fresh-slot/room domains, the middle
active word-state bridge and other dynamic/global/ordinary exits remain open.
