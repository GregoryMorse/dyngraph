# Next mathematical exit: certificate space during maintained updates

Existing obligations: S04.space, the ownership/reclamation portion of
S03.maintenance, and S01.model's final space-measure reconciliation.
Claim anchors: `LEX:lem:size`, `LEX:complexity:certificate_space`,
`LEX:extra:reclamation`, `LEX:extra:child_index` and `LEX:extra:cache`.
This refines D4 items 2-3; it creates no new major obligation.

The literal manuscript claim is O(n+m) certificate space at all times.
Start by distinguishing this from any broader total-workspace claim. Count
owned mathematical node/member records and the temporary records required
at the points covered by that claim. Standard indexed-list/dictionary ADTs
may supply justified linear-in-occupied-keys storage, including bounded
migration overlap. Do not re-encode each field or prove host allocation.

1. Freeze the exact mathematical ownership/record-count measure and complete
   initialized-history target before helpers. The target must cover actual
   initialization, registration, inert and active updates from that state;
   do not assume a no-garbage invariant or the desired peak-space bound.
2. Reuse `Size`'s static event-tree bound, the stored certificate correspondence,
   complete initialized history, input-derived finite words and exact n+m
   degree identities. Prove that the maintained owned records realize those
   mathematical live records. Reachability of the abstract tree alone does
   not prove absence of retained detached records.
3. Derive the ownership/reclamation invariant through the actual cut,
   correction and recording operations. Bound simultaneous old/detached/new
   records during the update, not only at return. An edited graph differs by
   one arc and at most two endpoints, so old/new graph-size expressions can
   be compared explicitly. Reuse paid destructive-cut/reclaim clients and
   the suffix event charge rather than assuming a number of frees or visits.
4. Account for leaf member storage, fringe groups, sparse marks/reset, walks,
   cleanup buckets and required migration overlap to the extent they enter
   the selected manuscript space measure. A temporary-node or dictionary law
   must expose its occupied-key count; supplying total O(n+m) as a contract
   is forbidden. Logical handle magnitudes do not allocate a dense array:
   their finite-word legality is already proved, separately from live storage.
5. Compose the proved space result with the accepted same-execution time
   theorem. Close only the actual original obligations discharged. Corrected
   components, ordinary BFS S05-S07 and final S08 retain their own exits.

Finite-domain proofs, retained-seed probability laws and time clauses must not
be rebuilt. Inactive fields of an unused backend, Python/interpreter behavior,
ABI, compiler stacks and concrete runtime allocation are outside this task.
All proof work must identify the precise missing mathematical fact above.

Use at most six submissions per unchanged approach, a source-bound strategy
review before seven, Lean 4.35.0-rc3 and the existing local/server guards.
Acceptance requires fresh source/type/allowed-axiom/imported-kernel evidence.
Preserve sources, drafts and frozen receipts, retire verified duplicate evidence
through the indexed storage workflow, and commit BFS only. No push or CI dispatch.

## Checked progress and next bounded work

[Certificatepeakfinal 09](CERTIFICATE_PEAK_ACCEPTED.json) establishes the
node-heap part of items 2-3: all present/detached records are counted during
the actual cut, boundary correction and resumed recording; initialization
and every initialized-history boundary are bounded. The exact scope and
formulas are in [the model mapping](CERTIFICATE_PEAK_MODEL.md).

The next exit is the remaining **same certificate space measure**:

| Existing item | Required proof | Status |
| --- | --- | --- |
| 1, finite words | Input-derived word widths on initialized histories | Complete, reuse unchanged |
| 2, node ownership | Exact present-node ownership, initializer/update node peak, all history boundaries | Complete for the named phases |
| 2, member/maps | Actual owner/done/cell-map support, leaf payloads and resident layout at every initialized-history boundary | Complete at boundaries; whole-call ownership/lifetimes remain open |
| 3-4, temporary phases | Fringe/group/walk/reset lifetimes and remaining registration, normalization and full entry peaks within the manuscript measure | Actual fringe/preparation and boundary/resume allocation observations compile, normalized to the edited graph; full RAM ownership/arena composition, dictionary caller overlap and other entry phases stay open |
| 4-5, composition | Existing dictionary resident occupancy and split/merge frame/output/migration storage are proved; compose all caller lifetimes and request/repair storage with the accepted time theorem | Dictionary laws complete; whole-call composition open |

Do not restart finite-word or time proofs, create a concrete backend gate,
or treat the node count as total word space. The mathematical completion
ledger remains 4/17 major exits and 12 registered claim/clause closures.

Resident/layout and dictionary law evidence: [Certificatespacefinal 06](CERTIFICATE_SPACE_ACCEPTED.json). The [model](CERTIFICATE_SPACE_MODEL.md) identifies the exact standard layout and remaining operational ownership obligations. The next acceptance must be the [whole-call space exit](CERTIFICATE_SPACE_FINAL_EXIT.md), rather than another resident-only or dictionary-only packet.
