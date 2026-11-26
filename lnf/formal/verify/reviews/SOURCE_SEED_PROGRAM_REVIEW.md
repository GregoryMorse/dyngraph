# Seed-program source refinement review

## Sources and scope

Pinned toolchain: `leanprover/lean4:v4.35.0-rc3`.

The original algorithm and DFS files are unchanged:

- `lnf/lnf_red.py` SHA-256 `23176d5146f29e143b5b9e214bbd7cd498312e4f95977b88c9b4688019fd6f2f`.
- `dfs.py` SHA-256 `46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c`.

This review records first-rehang seed, header, collector, preparation, parent/candidate and final-return refinements and generated operation counts. Physical dictionary/hash, sorting and integer runtime remains open.

## Source mapping

| Actual source | Checked model and fact |
| --- | --- |
| `lnf/lnf_red.py:19`, `eff` | `sourceEffProgram` distinguishes absent overlay keys from present keys whose value is zero. It returns the effective header and emits exactly two dictionary API operations. |
| `lnf/lnf_red.py:77-85`, affected discovery | `SourceAffectedProgram` preserves own-type tests, OLD header reads, CURRENT ancestor short circuits and every duplicate insertion attempt; its constructed set is a permutation of `affectedSet`. |
| `lnf/lnf_red.py:86-96`, lift and clearing | `SourceClearingProgram` preserves OLD climbs, conditional changed-header writes and singleton NONE records. The moved pass and guarded dictionary sweep derive the exact `clearingOverlay`, including chronological records. |
| `lnf/lnf_red.py:97`, recomputation union and sorted key | `SourceCandidateProgram` constructs the actual moved/affected union and proves every legal reverse-preorder sort API result equals `recomputeCandidates`; key/tuple reads and logical transferred items are counted. Physical sort implementation/runtime is open. |
| `lnf/lnf_red.py:101`, starting-parent construction | `SourceParentProgram` preserves dictionary presence and distinguishes Python None from zero, retaining zero after both set differences. |
| `lnf/lnf_red.py:102-110`, parent/seen traversal | `SourceRootQueryProgramRun` marks before the SAME instrumented query and reads its parent only on continuation. A rejected query stops before that read. Any legal parent-set enumeration is supported. |
| `lnf/lnf_red.py:111-112`, recorded heads and final demotions | `SourceDemotionProgram` derives the recorded-head set, skips NONE records and preserves the type/membership short circuits. Final enumeration occurs only after both phases succeed. |
| `lnf/lnf_red.py:98`, first seed comprehension | `sourceSeedFirstSlot` preserves source/self/back/eff short circuiting. An unheaded source makes one lift call; a headed source makes a guard lift call and, if its ancestor test passes, a second expression lift call. Each successful raw slot emits a set insertion even when its lifted key is already present. |
| First comprehension's set completion | `sourceSeedFirstPass` performs all raw slots before filtering; it derives intermediate-set membership, uniqueness and length. No per-slot filtered dedup replacement is used in the literal model. |
| `lnf/lnf_red.py:99`, recomputation filter | `sourceSeedSecondSlot` with `excludeHead = true` reads the effective header, tests against the query head, then tests the key against the head. |
| `lnf/lnf_red.py:107-108`, reattachment comprehensions | The same first pass, then `excludeHead = false`: the second filter has only the effective-header condition. |
| `dfs.py:247`, `do_isBackEdge` after source/self guard | `sourceSeedBackTest_guard` proves the parent/interval helper equivalent to `staticBack` on nonself sources under the jungle invariants. `sourceBackProgram` now expands parent lookup, inequality short circuit and the shipped ancestor helper, deriving the SAME Boolean on nonself sources; API/scalar counts are bounded by 16. |
| `lnf/lnf_red.py:20-23`, frozen `find_loop_head` value | `repairQuery` and `sourceQueryInspections_walk` bind each lift's value/inspection envelope to the unique terminating `ClimbRun`. `SourceHeaderProgram` now expands the literal while-guard operations and body and preserves the SAME frozen walk (see the current batch below). |
| `lnf/lnf_red.py:100,109`, `collapse` seed input | Legal intermediate-set enumeration produces exactly a permutation of `sourceRepairSeedBuild`. `sourceCollectRun_seed_permutation` preserves the SAME pop sequence, partial incoming scans, enqueues, body and outcome. |
| Both first-rehang phases | `rehangSeedProgramFlags` derives the actual true/false phase sequence from computed candidates. `SourceRehangSeedProgramRun` binds old strict headers, computed affected set, raw candidates and clearing-derived proper overlay. |

The set representations are mathematical lists. A permutation premise represents any legal enumeration of the actual intermediate set; its membership and size are derived by the first pass. It is not a supplied desired output or cost bound. The event counts describe named source operations and helper calls, not Lean list-membership runtime or assumed constant-time Python hashing.

## Seed-event envelope from the preceding batch

`sourceSeedEventWeight` charges an explicit `effRead` by its two dictionary API operations, a lift call by its proved header-inspection count, and each other named event by one. Some events are conservative iteration markers; exact machine instructions and helper overhead are not asserted.

For one query with raw predecessor list `P`, the bound is
`5 + 14 * |P| + 2 * sum(lift_inspections over P)`.
The second set is enumerated after first-pass deduplication and has at most `|P|` members. Header inspections include the final terminating inspection. The source seed-walk proof bounds their raw sum by `inDegree(head) * d_current`.

For the SAME first-rehang chronology, including repeated seedless queries and the final rejected query, the derived program bound is
`10 * n_old + 28 * m_current + 4 * m_current * d_current`.
The raw query prefix is at most `2n_old` and its current-degree sum is at most `2m_current`. The combined specialized insertion/deletion theorems add the SAME collector validation/pop/partial-scan/enqueue totals to obtain
`10 * n_old + 30 * m_current + 7 * m_current * d_current`.
The specialized callers use ordinary old/current validity, maintained forest, adopted-edge or deletion inclusion/region facts, and complete unique incoming representation. Actual trace existence is derived separately. There is no assumed desired cost, acceptance, current oracle, output family or whole-repair invariant.

## Manuscript correction and inventory review

The prior corrected wording incorrectly called all queried headers distinct. The audited uniqueness result concerns nonempty-seed collector attempts. `repeatedQueryBodyRows_value` preserves a raw query prefix revisiting a seedless `c`; all frozen finite evidence is retained.

The correction now says “nonempty-seed attempt headers are distinct.” The provenance record adds the existing witness root and the current paper digest. The supported inventory refresh changed exactly `red:cor:worst` and `red:inline:cost_multiplicity` (source text/hash only). Both rows were re-reviewed against the narrower uniqueness statement and remain under review. All other row metadata, source/proof hashes and references were compared and found identical: 74 reducible and 111 irreducible rows retain their previous progress. The four cost rows add 58 audit roots and remain partial or under review.

## Expanded header-helper events in the preceding batch

`SourceHeaderProgram` models `lnf/lnf_red.py:19-23` and `dfs.py:247,252,254`. `sourceHeaderLeft` reads the OLD header and skips overlay membership when it is nonzero. `sourceHeaderGuard_cleared` proves that a present key with value zero passes the left disjunction and evaluates the effective virtual-root interval ancestor test before stopping. It keeps those dictionary/helper events rather than treating the key as absent. Each continuing body calls `eff` again and assigns the returned parent.

`sourceAncestorProgram` reads both DFS interval tuples and models `range_subsetof`'s two tuple-index/comparison pairs, skipping the second pair when the first comparison fails. Its Boolean equals the option-aware interval ancestor relation, including the actual virtual-root interval. Call/return and API/scalar events are bounded by 12; `eff` has four events when its call/return are included, and the source back-edge helper has at most 16. `SourceHeaderRun` projects to the SAME `ClimbRun`. `sourceHeaderProgram_walk` refines any such witness with the SAME answer and continuing-iteration count, and its full generated event list has length at most 25 times the prior inspection count.

`SourceSeedPrimitive` expands eff, lift, ancestor and back-edge events in the original seed program. It preserves its result and set permutation. A query's primitive row has at most `5 + 44 * |P| + 50 * sum(climb_inspections over P)` events. `SourceSeedPrimitiveTrace` generates these rows at EVERY actual before-overlay of the SAME repair, with literal phase flags and one primitive row per source query/seed-program record, including seedless queries and the last rejection. Its projection retains exactly the original source rows, walks, collector pops/scans/writes and outcome.

The primitive seed-helper total is at most `10n_old + 88m_current + 100m_current*d_current`. Adding the SAME collector's previously checked validation/pop/partial-scan/enqueue structural counts gives `10n_old + 90m_current + 103m_current*d_current` for either TREE insertion/deletion outcome. Both specialized bounded-execution existence theorems construct the witnesses from ordinary maintained-state, graph/DFS and physical predecessor representation inputs. No cost certificate or accepted whole repair is a caller input. The three new modules register 59 public audit roots; four cost rows retain their partial/review statuses.

## Expanded collector and query prefix in the current batch

`SourceCollectProgram` models `lnf/lnf_red.py:29-40`: seed validation, self/back skips, the frozen header query, subtree validation BEFORE enqueue guards, and key/head, effective-header/head and visited-body tests in literal short-circuit order. `SourceVisitedFrame` relates remaining keys to the physical body; registry initialization and removal/insert at each pop derive and preserve that relation. The popped node is placed in the body before its incoming scan. Every actually scanned slot, duplicate enqueue attempt and the first failing slot is retained; untouched predecessor tails are excluded.

`SourceCollectPrimitiveRun` models `lnf/lnf_red.py:31-44`: initial body/worklist creation and logical seed-set item copying, while len/compare, arbitrary legal pop, body add, adjacency lookup, and the expanded incoming program. A rejection emits its actual return without overlay writes/record append. Success permits ANY legal physical body-set enumeration, and the sequential write function plus actual record append is proved equal to `writeBody` in the physical order and `SourceOverlayEquivalent` to the SAME reference commit under any legal body-set enumeration. The record constructor/append/return are counted. Set-copy item markers count logical transferred entries; Python hash probes, allocator/interpreter costs and actual table layout are separate runtime obligations.

The whole collector bound is `10 + 16*validatedSeeds + 8*pops + (44 + 25d_current)*scannedSlots`. The actual source run's SAME structural envelope yields `10 + 16*inDegree(head) + (52 + 25d_current)*E(body)` under ordinary current validity and physical seed/adjacency representations. Full collector construction includes the derived seed-set representation; no accepted outcome or cost certificate supplies these bounds.

`SourceRepairProgram` models both query callers at `lnf/lnf_red.py:98-100,107-109`. It combines the computed literal seed-helper events with len/nonempty and return-is-None tests and the SAME actual collector pops/scans/writes. Its true/false phase flags, old strict headers, computed affected set, clearing-derived proper overlay and raw candidate prefix are bound to the actual first rehang. The invoked/noninvoked branch is proved equivalent to literal seed-set emptiness. One event row is retained per actual query, including seedless repetitions and the final rejected query.

Ordinary-input existence and universal all-outcome TREE insertion/deletion bounds are derived without a wanted cost, current oracle/forest or whole-output/acceptance certificate. The generated first-rehang query-prefix count is at most `36n_old + 120m_current + 152m_current*d_current + 25m_current*d_current^2`. The `2n_old` raw query bound, `2m_current` degree bound and `m_current*d_current` chronological structural-envelope bound are internally derived through the SAME canonical source projection; no desired cost bound is a specialized caller premise. Three modules register 55 roots; four cost rows retain their partial/review statuses.

## Literal preparation and the same query prefix

`SourceAffectedProgram` constructs a deduplicated mathematical set while retaining every source insertion attempt in its event list. A nonzero header is added before the while test; the CURRENT ancestor helper may stop the OLD header chain. The derived `AffectedRun` and maintained OLD links give a discovery bound `2 + 18*|M|*d_old`.

`SourceClearingProgram` expands the literal lift guard, skipping the ancestor helper when affected-set membership already passes. The guard has at most 15 events; a skipped header reads and assigns its OLD parent, and the full climb costs at most 17 events per witnessed inspection. A changed lift writes an explicit optional header (including zero), constructs a singleton NONE record and appends it. An unchanged lift emits no write. The full lift costs at most `28*parentDepth_old(node)`.

The dictionary sweep retains a possible virtual-root key and the source root/moved/overlay short-circuit order. A present zero-valued overlay entry is present for the skip guard. `SourceHeaderDictionaryKeys` represents unique physical dictionary keys whose real-key order is the ordinary OLD registry; the root may occur anywhere or be absent. The sweep's freshness frame is derived from the actual moved pass and preserved by unique keys. It is not supplied to the maintained-state caller as a desired output certificate. `sourceClearingProgram_value` proves exact equality with `clearingOverlay`, including record order.

`SourcePreparationProgram` combines affected discovery and clearing. Its constructed set is a permutation of the canonical set, and membership congruence gives the SAME exact overlay even though the set enumeration differs. Ordinary OLD maintained forest, rehang-region and outside-parent inputs derive CURRENT proper headers for this actual prepared overlay. Its generated-event bound is
`13 + |M| + 5*nA + 18*|M|*d_old + 28*nA*d_old`,
where `nA = |M|` for an empty affected set and `n_old` otherwise. The complete nonempty-set dictionary scan is charged, including skipped/root keys.

The insertion/deletion bounded-execution theorems start the SAME instrumented query prefix from that actual preparation. They add the preceding query bound
`36n_old + 120m_current + 152m_current*d_current + 25m_current*d_current^2`.
No supplied prepared overlay, desired cost, current forest/oracle or accepted repair is a specialized caller premise. Graph-defined `sourceRehangMaximumDepth` and `sourceRehangMaximumEdges` are exactly `max(d_old,d_current)` and `max(m_old,m_current)`. `sourcePreparationQueryWork_maximum` proves they dominate the combined count; both bounded callers include the resulting shared-maximum bound. Three modules register 66 roots, and four complete cost rows retain their partial/review statuses.

## Parent/candidate control and final-return batch

`SourceParentProgram` expands the starting-parent comprehension and represents its moved/Python-None set differences. Three option layers distinguish dictionary absence, Python None and the DFS virtual-root zero versus real vertices. Ordinary complete predecessor-dictionary representation derives the real-parent set. Zero survives the set differences and reaches the while guard, where it emits no query. Parent construction has at most `7 + 5*|M|` generated API/logical-item events and at most `|M|` retained starting values. These are not assumed constant-time set-difference or table-copy costs.

`SourceRootProgram` uses a live cursor with a structural parent-depth budget. No timestamp gap, wanted runtime, completed output or successful repair supplies termination. Its full graph-defined query schedule equals `sharedAncestorWalks` on the chosen real-parent order. Arbitrary legal parent enumeration gives a permutation of the canonical root candidates and phase-local query uniqueness. The live run marks a fresh head before its SAME `SourceRepairProgramRun` query, emits its parent read/assignment only after continuation, and returns immediately on rejection. Flattening preserves every actual query row, frozen before-overlay, partial scan, body write and outcome. Ordinary-input execution exists, and control events are at most `1 + 5*|M| + 7*n`, including skipped zero/seen starts and final guards.

`SourceCandidateProgram` builds `set(moved) | affected` from the ACTUAL constructed affected set. The explicitly named `SourceReverseSortRepresentation` is the Python builtin sort API's semantic boundary: a permutation of its actual input with decreasing preorder keys. Preorder injectivity proves every legal API result equals the canonical recomputation order. It is not a full-output or cost certificate. The model does not substitute a sorting algorithm or claim its physical complexity. Moved/affected logical item transfers, union/sort/key calls and DFS tuple/index reads cost at most `5 + |M| + 5*n_old` generated events. Comparator, hashing, allocation and Python sort implementation/runtime remain open.

`SourceDemotionProgram` derives the deduplicated committed-head set from actual records, skipping NONE records and retaining duplicate real insertion attempts. It expands the final type test before new-head membership and list append. Its physical affected enumeration yields exactly `demotedHeaders` in that order, and any legal affected permutation yields a permutation of canonical demotions. The bound is `5 + 4*records + 6*|A|` generated events.

`SourceFirstRehangProgram` composes both literal phases and final return. A first-phase rejection emits no parent-construction/seen/final-demotion events. The parents and seen set are constructed only after recomputation success; demotions are enumerated only after complete root success. Flattening preserves the SAME query events and exact queried prefix for its actual chosen parent order. Ordinary maintained-state/preparation, dictionary, predecessor and legal sort/set-enumeration inputs derive execution; no desired cost, acceptance, current oracle/forest or final repair certificate is a specialized caller premise.

`SourceFirstRehangWork` derives final record counts from actual successful commits. All complete first-rehang generated-event overhead is at most preparation plus `19 + 11*|M| + 31*n_old` plus primitive query events. For adopted TREE insertion, exact subtree geometry derives the SOLE real starting parent internally. Consequently EVERY legal physical parent enumeration has the SAME preceding canonical query chronology, even if a zero start occurs in a different position. The existing query bound `36n_old + 120m_current + 152m_current*d_current + 25m_current*d_current^2` transfers to the actual complete first-rehang caller; preparation and the new overhead are added explicitly. All rejection outcomes, repeated/seedless queries and final partial scans are retained. Six modules register 83 roots; four full cost rows retain their partial/review statuses.

## Arbitrary deletion parent order and shared graph bounds

`SourceDeletionPreparation` derives `NonbackEntries` and NONE-only records for the ACTUAL constructed preparation from ordinary OLD forest, edge inclusion, rehang-region and outside-parent inputs. `repairAttemptTrace_lift_only_heads_nodup` applies to ANY chosen candidate list. That internally derived uniqueness bounds the SAME structural envelopes' per-node incidence by CURRENT parent depth and all nonnegative weighted work by the weighted CURRENT registry total times CURRENT maximum depth. No accepting repair, current oracle/forest, desired family or cost certificate supplies those conclusions.

`SourceFirstRehangDeletionWork` binds this to the actual live source cursor/query run under EVERY legal parent-set enumeration. The root order can differ from the old canonical parent order; the proof uses the source's own chosen sequence throughout. Phase-local uniqueness separately gives at most `2n_old` actual query rows and `2m_current` query degree. Repeated seedless rows and the final rejected prefix are retained. Source/reference projection preserves the SAME per-query before-overlays and envelopes, deriving incidence <= `d_current` and envelope degree <= `m_current*d_current`. The primitive query count is `36n_old + 120m_current + 152m_current*d_current + 25m_current*d_current^2`. The SAME preparation and complete candidate/parent/seen/demotion generated overhead are added. The arbitrary TREE-deletion parent-order capture/incidence/query-cost transfer gap is closed.

`SourceFirstRehangMaximumWork` derives a single bound from graph parameters, independent of execution. Let `m = max(m_old,m_current)` and `d = max(d_old,d_current)` as in the corrected manuscript. Ordinary complete OLD registry and moved-set uniqueness derive `|M| <= n_old` and `nA <= n_old`. The complete first-rehang generated-event count is bounded by
`32 + 84n_old + 46n_old*d + 120m + 152m*d + 25m*d^2`.
For a real update this is <= `297*(n_old*d + m*d^2)`. Positivity is derived from the actual insertion vertices or deletion subtree root; it is not a supplied wanted bound. BOTH TREE bounded-execution existence theorems construct proper preparation and live query witnesses from ordinary graph/state/dictionary/predecessor and legal sort/set representation inputs. No caller supplies a prepared-output, desired cost, accepted repair or final-output certificate. The deletion witness also retains its SAME incidence/degree bounds. Three modules register 12 roots; four full cost rows retain their partial/review statuses.

## Remaining proof obligations

The generated count covers scalar/helper/API and logical transferred-item events. Physical sort/builtin implementation, dictionary/set hash/equality/probe/resizing, integer and list-allocation/interpreter costs, concrete DFS/table/vertex/timestamp representations, cache/probe/enclosing/later-stage repair, snapshots/transactions/LCA/backend Delta, and full itemized/asymptotic runtime arithmetic remain open. Builtin semantic representation is an explicit API boundary; its physical runtime has not been proved. The complete update and unchanged correctness/refuted-claim corrections and empirical obligations of both ledgers remain active.

## Verification

The full unchanged checker passed on 2026-10-06 with 331 Lean sources and 3031 audited declaration roots under Lean 4.35.0-rc3. All 58 new roots and correction-provenance roots are present, and only the accepted logical axioms appear. Inventory and both ledgers agree; neither paper is fully verified. The independent immutable checkpoint `20261006T144304Z-2404e37892c2` passed with all original checker constraints; `.lnf-grind/result.json` records `ok: true` and both paper flags false.

Preceding header-helper batch: focused and full preserved verification passed under Lean 4.35.0-rc3 with 334 sources and 3090 audit roots, including all 59 new roots and all prior correction roots. Only accepted logical axioms occur; inventory and ledgers agree, and both paper-completion flags remain false. The independent immutable checkpoint `20261006T145939Z-6d45793d5547` passed; `.lnf-grind/result.json` records `ok: true` and all original checker constraints passed.

Current collector/query-prefix batch: focused and full preserved verification passed under Lean 4.35.0-rc3 with 337 sources and 3145 roots, including all 55 new roots and prior correction roots. Only accepted logical axioms occur; inventory and ledgers agree and both paper flags remain false. The independent immutable checkpoint `20261006T152918Z-8324a78fa534` passed; `.lnf-grind/result.json` records `ok: true` and all original checker constraints passed.

Preparation batch: focused verification of `SourcePreparationProgram` passed for 278 local modules under the guarded runner. The full unchanged guarded audit passed on 2026-10-06 with 340 sources and 3211 roots under Lean 4.35.0-rc3. All 66 new roots and prior correction roots are present with accepted logical axioms only. Current source hashes match the report, inventory and ledgers agree, and both paper flags remain false. The independent immutable checkpoint `20261006T162134Z-199edb6d3115` passed; `.lnf-grind/result.json` records `ok: true`, all original checker constraints passed and both paper flags false. No manuscript, algorithm or checker input changes were made.

Parent/candidate/final-return batch: focused guarded verification passed through `SourceFirstRehangWork` (284 local modules) under Lean 4.35.0-rc3. All 83 public roots are registered. The full unchanged guarded audit passed on 2026-10-06 with 346 sources and 3294 roots. All 83 new roots and prior correction roots are present with accepted logical axioms only, current source hashes match, inventory and ledgers agree, and both paper flags remain false. The independent immutable checkpoint `20261006T165637Z-8c1b3ec52a3c` passed; `.lnf-grind/result.json` records `ok: true`, all original checker constraints passed and both paper flags false. No manuscript, algorithm or checker input changes were made.

Deletion-order/shared-maximum batch: focused guarded verification passed through `SourceFirstRehangMaximumWork` (287 local modules) under Lean 4.35.0-rc3. All 12 new roots are registered. The full unchanged guarded audit passed on 2026-10-06 with 349 sources and 3306 roots. All 12 new and prior correction roots are present with accepted logical axioms only, current source hashes match, inventory and ledgers agree, and both paper flags remain false. The independent immutable checkpoint `20261006T181953Z-174c0e3b92e6` passed; `.lnf-grind/result.json` records `ok: true`, atomic source capture and all original checker constraints passed. No manuscript, algorithm or checker input changes were made.

Runtime provenance for the next physical-implementation job: `RUNTIME_ENVIRONMENT.json` records the observed CPython 3.9.25 verification interpreter, binary digest, 64-bit pointer/hash words, 30-bit integer digits and unchanged prototype source hashes. Matching C implementation-source provenance and physical cost guarantees remain unverified. The next job begins with set-iterator allocated-slot/prefix scanning, preserving the SAME source queries and structural-envelope weights.

Subsequent predecessor-iterator batch: `PythonSetIterator`, `SourceIncomingSetIterator`, `SourceRepairSetIterator` and `SourceFirstRehangSetIterator` register 51 roots. The reviewed upstream scan is pinned to CPython release commit `0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847`. Complete/partial allocated-slot scans and next-call counts are derived, and EVERY existing collector and chronological repair run admits annotations preserving its SAME keys, pops, enqueue rows, overlay writes, seedless repeats and final rejection. BOTH actual TREE first-rehang branches have predecessor-slot total at most `sum_v capacity(pred[v]) * (d_current + 2)`, with phase/envelope multiplicity derived internally. This covers the raw predecessor seed comprehension and collector predecessor iterations only. No capacity-density or constant-time hash assumption is made. The focused guarded build passed for 290 modules; the full unchanged guarded audit passed on 2026-10-06 with 353 sources and 3357 roots, accepted axioms only and matching current Lean/claim hashes. Four cost-row statuses and both paper flags remain unchanged. Matching vendor source, complete source-blob digest, heap/object/machine binding, retained-capacity and remaining runtime/whole-update obligations remain open. See `PYTHON_SET_ITERATOR_REVIEW.md`; the next job is literal physical set mutation/probing/resizing and integer hashing from ordinary update history.

Subsequent allocation/mutation/probe batch: `PythonSetAllocation`, `PythonSetMutation`, `PythonSetProbe` and `SourceSetCapacityHistory` register 66 roots. Literal resize doubling and successful-add allocation size are derived, found-discard retains capacity/fill while reducing active count, and computed history peak gives capacity <= `8+8*peakUsed` with a derived unused slot. Ordinary matching history metadata transfers BOTH actual TREE predecessor-scan bounds to `(8*n_current+8*sum historicalPeakUsed)*(d_current+2)`, preserving the SAME all-outcome source trace. Concrete graph/lifecycle/lookup/rehash/heap realization remains open. Partial probe windows and exact return prefixes have <=10 slot inspections per ACTUAL round and <=one equality call per inspected slot. Literal wrapped right-shift/AND updates have a proved modulus decode; 64-bit perturb vanishes after thirteen updates. No uniform round budget or complete lookup termination is assumed or proved. Focused and full original guarded verification passed with 357 sources and 3423 roots; all 66 new roots have accepted axioms only. Four cost-row statuses and both paper flags remain unchanged. Next: full-period coverage of the SAME zero-perturb schedule and lookup existence/bounds from the derived unused slot, then actual mutation/rehash/history and integer hash/equality binding. See [PYTHON_SET_MUTATION_PROBE_REVIEW.md](PYTHON_SET_MUTATION_PROBE_REVIEW.md).

Subsequent full-period/lookup-termination batch: `PythonSetProbePeriod`, `PythonSetProbeTermination` and `SourceSetProbeLookup` register 40 roots. Computed geometric divisibility and exact return times derive full-period coverage of the SAME zero-perturb `(5*i+1)` schedule modulo power-of-two capacity. The result binds to the actual wrapped source states after thirteen warmup updates, deriving lookup existence and EVERY frozen-key run's round/slot budgets `13+capacity` and `10*(13+capacity)` without a supplied quota or accepted output. Exact terminal unused/active entry and last tested index are retained. Ordinary SAME-array/matched-history metadata derives unused space, safe reads/window guard and per-lookup peak bounds `21+8*peakUsed` rounds and `210+80*peakUsed` inspections. The source-control full-period/outer-quota/termination gap is closed. Concrete placement/cache/identity/type/hash/protocol/equality/heap/callback/vendor and full runtime/caller realization remain open; no constant-time lookup or paper status is promoted. Focused and full original guarded verification passed with 360 sources and 3463 roots, accepted axioms only and matching current Lean/claim/paper digests. Four cost-row statuses and both paper flags remain unchanged. Next: actual terminal-index slot updates and placement/key/cache/rehash/history invariants, then concrete integer hash/equality and remaining runtime charges. See [PYTHON_SET_PROBE_TERMINATION_REVIEW.md](PYTHON_SET_PROBE_TERMINATION_REVIEW.md).

Subsequent indexed mutation and logical lookup batch: `PythonSetProbePlacement`, `SourceSetProbeMutation` and `SourceSetProbeInvariant` register 58 roots. Actual unused returns derive physical no-hole routes. The SAME indexed active/dummy writes preserve key/cache/object-value, placement and uniqueness from empty birth; lookup verdicts and add/discard key-set changes follow internally. Exact count changes agree with metadata branches for non-resizing operations, and unsigned resize-guard multiplication is explicit with derived no-wrap bounds for valid tables with at most 61 index bits. These array/control results retain the pre-resize handoff; literal clean insertion, complete rehash/allocation/history/heap and concrete integer/vendor binding remain open. See [PYTHON_SET_INDEXED_MUTATION_REVIEW.md](PYTHON_SET_INDEXED_MUTATION_REVIEW.md). Neither paper nor the Goal is complete.

Subsequent clean insertion and complete rebuild batch: `PythonSetCleanInsert`, `SourceSetCleanInsert`, `SourceSetRehash` and `SourceSetResize` register 51 roots. The literal NULL-only scan has no equality callbacks; actual terminal writes retain cached keys/identities and derive no-hole placement. Every old memory slot is scanned, each active payload is clean-inserted into the SAME evolving fresh array, and unused space, complete existence, key/cache/placement/uniqueness/fill=used metadata and probe costs are internally derived at the computed allocation size. The embedded eight-slot/no-dummy no-op and both active-selection branches are retained. This closes the finite array/control clean-insert/rebuild/resize job; malloc/memset/alias/byte/signed/error/refcount/vendor/graph-history and concrete integer/runtime bindings remain open. See [PYTHON_SET_REHASH_REVIEW.md](PYTHON_SET_REHASH_REVIEW.md). Neither paper nor the Goal is complete.

Subsequent stored-counter mutation-history batch: six modules register 77 roots. The literal PyMem_NEW guard retains rejection/failure and derives word ranges; SAME lookup/writes/resize compose into full request traces with a final allocation error and its actual partial write. C mask/used/fill fields are explicit: guards read stored counters and field writes are literal, with count/array matching derived from birth. Completed per-node histories derive the formerly assumed history representation and aggregate allocated-capacity bound. This is the finite array/stored-field/primitive-allocation-response model; graph/heap/ABI/refcount/vendor and concrete integer/copy/merge/clear/rollback bindings remain open. See [PYTHON_SET_STORED_HISTORY_REVIEW.md](PYTHON_SET_STORED_HISTORY_REVIEW.md). Both papers remain incomplete and the Goal stays active.


Graph receiver/history batch: six modules register 88 roots. Fresh set-object identities and literal succ/pred dictionary receivers derive causal stored-counter histories, graph-reference liveness/injectivity, alias observation and other-object API frames. The SAME ordered succ[a] then pred[b] calls derive both adjacency updates, including self-loops and repeated adds; remove distinguishes missing KeyError and allocation errors retain actual partial writes. Root and endpoint birth orders and the succ-presence/self-loop guard are proved, and ordered edge-call execution exists with either normal/error result from ordinary registered/stable-key inputs. Actual incoming-table history/count matching and aggregate historical-capacity bounds now follow from the global receiver trace, without supplied completed per-node histories. These are dictionary/set API identity proofs; native heap/table ownership, dictionary errors, callback/value/refcount/GC effects, succ_to_pred, pruning/rebirth, copies/merge/clear/rejection rollback, concrete integer/vendor/machine and remaining whole-update obligations stay open. See [SOURCE_GRAPH_SET_OBJECT_REVIEW.md](SOURCE_GRAPH_SET_OBJECT_REVIEW.md). Four cost-row statuses and both paper flags remain unchanged; the Goal stays active.


Constructor/lifetime batch: five modules register 80 roots. Ordinary dictionary unbinding, retained aliases and successful final-release provenance preserve actual receiver histories and allow released identities to be reused with empty new-birth histories. Literal stored-length prune guards derive empty keys; succ-before-pred deletion preserves root/other references and adjacency, and the self-loop second guard is retained. The SAME succ_to_pred dictionary births and ordered pred[y].add(x) calls derive normal incoming membership, collector-compatible tables and count/history capacity matching from ordinary source/graph representation and the prior lifetime trace. Every outgoing object record is framed even on allocation-error outcomes, and complete table iterator yields retain the actual dictionary/table order. Native allocation/refcount/heap/callback and lazy constructor error-prefix iterator charges, copy/merge/clear/rejection rollback and all prior full-paper obligations remain open. See [SOURCE_GRAPH_CONSTRUCTOR_LIFECYCLE_REVIEW.md](SOURCE_GRAPH_CONSTRUCTOR_LIFECYCLE_REVIEW.md). No cost-row status or paper flag is promoted; the persistent Goal stays active.


Nested constructor iterator batch: four modules register 50 roots. Actual set-next scans are interleaved with SAME pred[y].add(x) calls, and the failed-add outcome stops before another next/vertex scan while retaining the partial set write. Finite row/nested execution and outgoing field/table frames are derived. Every represented outcome has executed adds<=m, slots<=sum original allocated successor capacities, set-next<=m+n and outer dictionary-next APIs<=n+1; normal totals are exact. Actual receiver histories also derive the slot bound 8*n+8*sum computedHistoricalPeakUsed. The same output projects to prior constructor/collector/history tables, and bounded execution follows from ordinary lifetime/dictionary/key/allocator inputs without output, completed-history or wanted-budget certificates. Native iterator creation/object/dictionary birth exceptions, owned/shared table/heap/ABI/refcount/GC/type/hash/equality/callback/vendor/interpreter/runtime and all prior whole-paper obligations remain open. See [SOURCE_GRAPH_NESTED_ITERATOR_REVIEW.md](SOURCE_GRAPH_NESTED_ITERATOR_REVIEW.md). No cost-row or paper status is promoted; the Goal stays active.


Native word memory/layout batch: six modules register 119 roots. Live allocation subviews and owned primitive traces derive aligned address/range and other-object frames. Signed cached hashes and pointer words decode to SAME entries; actual key/hash stores project to SAME indexed array mutations. The explicit non-trace eight-byte ABI derives stored birth fields and borrowed smalltable, and embedded scratch-copy staging preserves saved old entries while blanking aliased smalltable; used is unchanged and scratch is disjoint from the whole object. These are conditional word/layout/primitive-effect proofs; full native calls/rehash/free/refcount/GC/dynamic value/callback/ABI/binary/runtime remain open. Finite host observations/header digest are separate evidence. See [NATIVE_SET_MEMORY_REVIEW.md](NATIVE_SET_MEMORY_REVIEW.md). Four cost-row statuses and both paper flags remain unchanged; the Goal stays active.


Native lookup/mutation-prefix batch: six modules register 71 roots. Initialized owned reads and literal counter/key/hash writes derive SAME stored/array prefixes, signed-safe counters and protected storage frames. Native loaded-table probe control preserves actual indices, verdicts, positions, rounds and equality counts, with all executed words initialized/owned and bounded existence from ordinary inputs. All six stored-call branches derive native prefixes; allocation error retains its actual partial add, and successful resize remains a native handoff. Ordinary inputs construct decoded calls and native prefixes, with count/storage matching derived and conditional signed query-word encoding explicit. Full native resize/free/refcount/callback/GC/ABI/source-binary/integer/machine and whole-paper obligations remain open. See [NATIVE_SET_CALL_PREFIX_REVIEW.md](NATIVE_SET_CALL_PREFIX_REVIEW.md). No cost-row or paper status is promoted; the Goal stays active.


Native clean/rebuild/resize-body batch: seven modules register 46 roots. Actual key-only clean scans and SAME pointer/cache stores lift every old memory slot, with initialized owned chronology and source/header frames. Literal computed-capacity staging/rebuild derives final heap fields/counts/arrays and native key-probe totals while used stays fixed during partial insertion. Live current storage/positive capacity and signed bounds are explicit/derived. Embedded old words are copied to separate scratch BEFORE alias clearing; its complete rebuild matches and the ORIGINAL old-malloc flag is false. This is successful aligned-word resize BODY BEFORE FREE; full no-op/allocation/release/call/refcount/callback/GC/byte/ABI/binary/machine and whole-paper work remain open. See [NATIVE_SET_REBUILD_REVIEW.md](NATIVE_SET_REBUILD_REVIEW.md). No cost-row or paper status is promoted; the Goal stays active.


Native client-lifetime batch: six modules register 48 roots. Actual owner retirement invalidates old leases while current disjoint views/words are preserved; fresh valid primitive return ranges derive allocation and old client frames. Literal sixteen-byte PyMem_NEW failure preserves clients/partial adds. Captured ORIGINAL pointer selects release AFTER SAME native rebuild, preserving final stored fields/new current ownership; embedded old storage is retained. Owned no-op header reads and successful malloc/rebuild/release compositions are derived. This is logical client initialization/lifetime projection, not physical zeroing or installed allocator/refcount/GC/callback/machine completion. Unified complete native driver and whole-paper work stay open. See [NATIVE_SET_LIFETIME_REVIEW.md](NATIVE_SET_LIFETIME_REVIEW.md). No cost-row or paper status is promoted; the Goal stays active.


Native resize/stored-call driver batch: three modules register 20 roots. Literal initialized fields and actual guarded malloc response select all five resize paths. Ordinary inputs construct SAME native body/original-pointer release and final client fields/counts/keys/current storage/costs. ALL six stored call branches compose SAME lookup and owned prefix with actual post-write guard/minimum; malloc error retains the partial add. Exact decoded call/result and lookup/rehash cost identity, every executed owned initialized lookup read, normal logical invariants and error field values are derived. Scope is conditional aligned-word client composition; projected phase paths alone do not certify arbitrary native body executions. Native current-owner/scratch readiness and histories, allocator/refcount/callback/GC/byte/source-binary/machine/whole graph and paper obligations remain open. See [NATIVE_SET_RESIZE_DRIVER_REVIEW.md](NATIVE_SET_RESIZE_DRIVER_REVIEW.md). Four cost-row statuses and both paper flags remain unchanged; the Goal stays active.


Native receiver readiness/history batch: four modules register 38 roots. Ordinary initial range separation derives actual whole-table owner survival and retained scratch leases through SAME resize/release and all stored call outcomes. Finite native single-receiver execution uses actual current heap/fields and state-dependent primitive allocator responses, stops at the first allocation error, and retains its partial add. Normal prefix readiness/metadata/placement invariants and all-outcome returned native fields/counts/live storage/call counts are derived. Owned empty reset supplies birth; SAME history gives retained capacity <=8+8*computedHistoricalPeakUsed even on failure. No completed history/output/cost/final-owner/frame is an existence premise. Shared graph/other-receiver/alias/iterator frames and allocator/refcount/GC/byte/binary/machine/full runtime remain open. See [NATIVE_SET_RECEIVER_HISTORY_REVIEW.md](NATIVE_SET_RECEIVER_HISTORY_REVIEW.md). Four cost-row statuses and both paper flags remain unchanged; the Goal stays active.


Native client footprint/frame batch: eight modules register 40 roots. Actual owned word events derive exact write addresses and staging/rebuild footprints. SAME body/scratch/malloc/original-pointer release derives protected live words/views/whole-owner frames through all five resize and six stored call choices. ONE same-result call preserves ALL mapped separated other receivers' actual fields/counts/current storage/whole owners/readiness on the shared heap, from ordinary initial ranges. No completed output/history/cost/final-frame certificate is an existence premise. Scope excludes key refcount/callback/GC/exception and allocator metadata/library/byte/binary/machine effects; actual graph address/receiver binding, shared post-update separation and whole runtime remain open. See [NATIVE_SET_CLIENT_FRAME_REVIEW.md](NATIVE_SET_CLIENT_FRAME_REVIEW.md). Four cost-row statuses and both paper flags remain unchanged; the Goal stays active.


Native shared-registry and graph-call batch: seven modules register 48 roots. Actual selected destination geometry derives post-update object/table/scratch separation, all peer stored fields and whole-owner readiness on ONE shared heap. Finite registry histories use actual current records and stop at the first allocation error. Native graph receiver addresses are bound to the existing succ/pred dictionary references and object history records. Ordered finite graph calls internally construct each source request from its CURRENT native receiver and update that SAME native result and source record together. Actual emitted events project to SourceGraphSetRun; allocation failure or remove-missing KeyError stops before another request while retaining the actual partial write. The literal succ[a] then pred[b] request list has normal/error execution, including a=b self-loops without a distinct-endpoint premise. Normal runs derive continuing global native/source readiness; every returned result retains binding and separation, and executed-event/cost counts agree and are bounded by requested calls. Ordinary initial representation, live shared ranges, stable values and fresh primitive payload provenance are inputs; desired output, history, frame or cost bounds are not existence premises. Scope remains conditional aligned eight-byte word CLIENT effects and dictionary/set API binding. Native dictionary/object/iterator construction, errors, refcount/GC/callback/exception/allocator metadata/library/byte/compiler/ABI/source-binary/type/integer/machine, constructor iterator interleaving, copy/merge/clear/rollback and whole runtime remain open. NEXT: compose owned empty receiver births with shared registry insertion and actual graph constructor/iterator histories, retaining allocation/error prefixes and actual source order. All prior later-stage/backend/correctness/full corrected arithmetic/empirical obligations remain unfinished. Four cost-row statuses and both paper flags are unchanged; the Goal stays active. See [NATIVE_SET_REGISTRY_REVIEW.md](NATIVE_SET_REGISTRY_REVIEW.md).


Native graph payload birth/constructor batch: four modules register 40 roots. Primitive valid fresh object payload allocation precedes the SAME literal empty-set reset and registry insertion. Freshness derives absent old native/source object records, disjoint scratch/peer views, post-insertion separation, ALL old receiver fields/whole owners/readiness and new receiver readiness on ONE shared heap. Actual allocation and six reset events are exposed. State-dependent primitive allocation responses construct finite graph birth prefixes, with None stopping before reset/dictionary birth or another allocation; successful event order, attempt bounds, reference registration and arbitrary old owned word/view frames are derived. The pred dictionary comprehension now constructs its native receiver births in the supplied dictionary order, retains outgoing records/words and empty incoming keys on every birth outcome, and derives ALL incoming references after successful birth completion. Those SAME born fields/registry, rather than supplied completed receiver histories, construct the following ordered pred[y].add(x) native calls on the actual current heap. Normal complete constructor output derives key-in-pred[y] iff key is an enumerated source and y is in its original successor keys. Every represented outcome retains outgoing object records, native/source result binding and shared separation, with actual source event prefix and add-call count bounded by the original enumerated successor edges. Object payload allocation error and set-method allocation error remain distinct: the former has no failed birth source event and starts no adds; the latter retains its partial native add. Scope remains aligned eight-byte word CLIENT payload allocation/reset/call effects and graph dictionary/set API binding, not native object/type/refcount/GC allocator or dictionary implementation. Literal native iterator reads/interleaving/creation, dictionary allocation/errors, exception/callback/dynamic values, allocator metadata/library/byte/compiler/ABI/source-binary/type/integer/machine, copy/merge/clear/rollback/full runtime remain open. NEXT: bind literal set-next scans and native current outgoing word reads to these SAME born-registry constructor calls, derive stable outgoing heap fields/slots and exact lazy error prefixes/charges without final iterator/table certificates. All prior later-stage/backend/correctness/full corrected arithmetic/empirical obligations remain unfinished. No cost-row status or existing runtime/paper flag is promoted; the Goal stays active. See [NATIVE_GRAPH_BIRTH_REVIEW.md](NATIVE_GRAPH_BIRTH_REVIEW.md).


Native current-word scan/constructor batch: six modules register 44 roots. Literal NULL/dummy/active key-loop paths read current initialized owned table words, retain short-circuit order and active return read, and project to SAME decoded slot scans from ordinary stored fields. Actual used/table/mask reads precede each scan. Graph reference uniqueness derives outgoing/incoming receiver distinction even for self-loops; SAME native pred-add effects frame outgoing words/whole-owner readiness and retain the actual physical cursor suffix on the updated shared heap. Complete row and nested execution starts from actual graph refs/records/current fields, constructs each scan then SAME native pred[y].add(x), and stops before another scan or vertex after failed add. Actual incoming object birth prefix starts this body; object payload failure starts no scans/adds. Normal output derives transposed incoming membership. All represented outcomes retain outgoing records, native/source result binding, shared separation and SAME source event prefix including the failed add's partial write. Body inspected slots are bounded by original enumerated outgoing allocated capacities C; key-word expression reads by 3*C, header word expressions by 3*setNext, body set-next calls by m+n and outer dictionary-next APIs by n+1, where n is enumerated vertices and m is their original successor-key entries. These are actual source word-expression/API counts, not generated machine loads or constant-time library/hash bounds. Ordinary initial live range/field/value/allocator facts derive the complete traces; no final frozen table, iterator history, frame or wanted cost/output certificate is an existence premise. Scope is conditional attached/stable iterator scan BODY at the aligned eight-byte client interface. Iterator-object allocation/si_set/si_used/si_pos/len fields, sticky size-mismatch and detached-next paths, iterator release/refcount/GC/exception/type, dictionary-slot implementation/errors, compiler/byte/ABI/source-binary/integer/hash/equality/machine/whole runtime remain open. NEXT: own fresh iterator payload and literal initialization, bind saved used/cursor/len/pointer words to these SAME scan bodies and derive guards/cursor writes/detachment/creation errors plus peer frames; then actual dictionary/refcount/GC/runtime and remaining full-paper work. All prior later-stage/backend/correctness/full corrected arithmetic/empirical obligations remain unfinished. Existing runtime flags, four cost-row statuses and both paper flags are unchanged; the Goal stays active. See [NATIVE_GRAPH_NEXT_REVIEW.md](NATIVE_GRAPH_NEXT_REVIEW.md).


Native iterator payload/field row batch: twelve modules register 82 roots. Fresh six-word client payload allocation and literal initialization derive current saved used, position zero, length hint and set pointer. NULL and changed-size/sticky guards are actual loaded paths. Cursor and length writes precede the final active key read; exhaustion writes the advanced cursor then NULL set pointer. Ordinary current fields derive a stable physical cursor, which SAME pred adds preserve on the updated shared heap, including self-loops. Finite rows allocate from actual current graph references, stop before scanning on payload creation failure, and stop before a later scan after failed add while retaining its write. SAME source-call projection, event/cost counts, next API count <= suffix keys+1 and inspections <= original suffix capacity are proved. This is conditional aligned-word CLIENT field/payload work; native GC allocator/type/header/refcount/exception/dictionary/byte/compiler/full runtime remain open. NEXT: all-outcome row fields/ownership/binding and normal readiness/detachment, literal word-expression costs, then actual iterator-created outer constructor and lifetime cleanup. All remaining full-paper obligations persist; existing runtime booleans, all row statuses and both paper flags are unchanged. The Goal stays active. See [NATIVE_SET_ITERATOR_REVIEW.md](NATIVE_SET_ITERATOR_REVIEW.md).


Native created-iterator constructor batch: eight modules register 28 roots. SAME next/row outputs derive owned iterator words, shared binding/separation, outgoing record and normal NULL pointer/final cursor/zero len/current readiness. Source event/cost prefix and iterator allocation versus failed-set-call distinctions are retained. Actual current iterator-created rows compose the outer order and SAME incoming-object birth prefix; normal output derives incoming transpose, and all outcomes frame outgoing records. With n enumerated vertices, m original successor-key entries and C original outgoing capacity sum: inspections<=C, next APIs<=m+n, iterator allocation attempts<=n, dictionary-next APIs<=n+1 and literal next read/write events<=2*C+10*(m+n). Source counts do not establish machine timing or C<=O(m). Scope remains conditional aligned-word client payload/field/API binding; actual iterator lease retirement/GC/type/refcount/exception/dictionary/byte/full runtime remain open. NEXT: whole iterator owner survival and normal/error teardown/lease retirement, then actual refcount/GC/type/exception and dictionary implementation. All prior full-paper obligations persist; existing runtime booleans, statuses and paper flags remain unchanged. The Goal stays active. See [NATIVE_CREATED_CONSTRUCTOR_REVIEW.md](NATIVE_CREATED_CONSTRUCTOR_REVIEW.md).


Native iterator client release and counter batch: eleven modules register 52 roots. SAME actual calls retain whole iterator owners and memory validity; normal and failed-add rows read returned si_set then release the client lease. Allocation failure has no payload read/release. Released outer rows and SAME incoming births retain source event/cost prefix, outgoing records/binding/separation, normal readiness/transpose and finite charges. Retired addresses may be reused under actual current freshness. Next+release source read/write events<=2*C+10*(m+n)+n, with release reads<=allocation attempts<=n. Literal current owned signed-safe reference counter read/store bodies derive exact counts, deallocator handoff on zero and set/iterator field frames BEFORE that handoff. Client retirement does not certify physical zeroing, GC untrack/XDECREF/GC_Del/type/allocator/library/byte/runtime, and counter bodies still need binding to SAME creation/yield/normal/early teardown and actual alias/reference histories. NEXT: those reference-count bindings and literal GC/type/header/deallocator/exception/dictionary implementation, then remaining full-paper work. All statuses, existing runtime flags and both paper flags remain unchanged; Goal active. See [NATIVE_ITERATOR_RELEASE_REVIEW.md](NATIVE_ITERATOR_RELEASE_REVIEW.md).


Iterator set-reference binding: six modules add 30 roots. SAME fresh client allocation, set INCREF, field initialization, actual scan/pred-add row, one set DECREF and client retirement share their current heaps. The row frames the acquired count; normal NULL-detached and failed-add attached teardown both restore the initial positive count without a set type-deallocator handoff. Allocation failure changes no count and emits no field events. Exact acquisition/exit events are 8+3, separate from actual next and set-call events. Every actual packet preserves source projection/outgoing records/binding/separation; normal readiness and predecessor membership are derived. Scope uses an ordinary initialized positive signed-safe set count; iterator header/type/GC allocation, global birth/alias counts, yielded-key/iterator references, native dictionary/callback/byte/runtime and full-paper obligations remain open. See [NATIVE_ITERATOR_SET_REFERENCE_REVIEW.md](NATIVE_ITERATOR_SET_REFERENCE_REVIEW.md). All claim statuses and preceding runtime/paper flags remain unchanged; Goal active.


Iterator header/dispatch prefix: four modules add 33 roots. Conditional static non-debug/non-trace/non-tracemalloc header initialization writes type, reads actual type flags, tests HEAPTYPE, then derives birth count one before SAME set INCREF/client fields. Actual created rows preserve that header and owner through normal/failed-add outcomes; creation charges are 11 word events, zero on allocation failure. Zero-DECREF plus actual type/destructor loads expose a four-event prefix before callback handoff. GC allocation/collection/prefix/track/untrack/free, callback/descriptor survival and teardown composition, yielded-key/global aliases/dictionary/byte/full runtime remain required. See [NATIVE_ITERATOR_HEADER_REVIEW.md](NATIVE_ITERATOR_HEADER_REVIEW.md). All preceding booleans, statuses and paper flags remain unchanged; Goal active.


Physical GC-prefix/owner batch: five modules add 51 roots. An eight-word whole allocation at GC base supplies the returned six-word iterator and header/prefix subviews; two literal zero-prefix stores precede the still-pending generation-count/collection phase. Actual current allocation failure and old-client range/word/readiness frames are derived. Literal GC track/untrack bodies expose current owned reads, exact masked link writes and tracked/zero-next results, allowing a shared generation-head neighbor; their word-event counts are six and one-or-nine. SAME field/pred-add rows retain the whole GC owner and prefix through normal/failed-add outcomes. Whole-owner primitive release invalidates the payload lease. Global GC context/list invariants, int-byte generation/control/collection, actual header/reference/track/destructor/GC_Del composition, type/key/global aliases and allocator/callback/dictionary/byte/full runtime remain required. See [NATIVE_GC_ITERATOR_REVIEW.md](NATIVE_GC_ITERATOR_REVIEW.md). Prior runtime flags, all statuses and both paper flags stay unchanged; Goal active.


GC generation-byte/control prefix: four modules add 60 roots. Conditional little-endian byte memory proves exact four-byte scalar store/load, valid initialized byte/word projection and separated client frames. Signed-safe nonnegative C int increment and positive-only decrement expose actual owned byte events. Six lazy GC collection-guard paths use signed count/threshold comparison, repeated threshold read and current error pointer; SAME increment then guard derives count+1, collection-request decision and 4..8 prefix events. TRUE is pending collector handoff. Initial physical fields/ranges and signed increment room are ordinary inputs; global count/context/layout, byte/word allocation bridge, collector/header/track/row/destructor/GC_Del composition and full runtime remain open. Finite current Python observation is little endian, int4/pointer8; it is not universal ABI or actual GC-offset/source-binary evidence. See [NATIVE_GC_BYTE_CONTROL_REVIEW.md](NATIVE_GC_BYTE_CONTROL_REVIEW.md). Prior flags, all claim statuses and both paper flags remain unchanged; Goal active.


GC byte/word allocation bridge: five modules add 39 roots. Exact eight-byte little-endian stores and whole-owner byte allocation/retirement refine unchanged aligned word effects, with optional bytes retaining initialization/lifetime meaning. SAME actual 64-byte GC malloc/whole allocation, two zero-prefix stores, generation count increment and six lazy guard paths share their current byte heaps. Old control fields are preserved through prefix construction; count+1, collection request, mapped client readiness/records before handoff, at most ten byte events and an actual owned allocation/event run are derived. Old count ownership derives fresh whole-range separation and zero-prefix/borrowed-iterator survival through count writes. NULL stops before error construction and TRUE before collector effects; completed GC_New/native return remains open. Ordinary initial matched byte/word representation, physical fields/ranges, primitive malloc provenance and signed room supply existence. Actual context/layout/global count/list/collector and following header/reference/track/row/destructor/GC_Del, key/alias/dictionary/allocator/library/compiler/ABI/source-binary/machine/full runtime and remaining full-paper obligations remain required. See [NATIVE_GC_BYTE_BRIDGE_REVIEW.md](NATIVE_GC_BYTE_BRIDGE_REVIEW.md). All previous runtime booleans, claim statuses and both paper flags stay unchanged; Goal active.


GC byte header/acquisition batch: four modules add 24 roots. Generic owned scalar word traces construct actual byte heaps/read-store events with each intermediate aligned word projection and exact event count. The syntactic scalar condition is derived for the body; bulk memset/memcpy realization remains separate. SAME actual GC allocation/count/guard preserves old owned views and branches to pending NULL error construction, pending TRUE collector, or FALSE static header/set INCREF/field initialization on the already owned iterator subview. No second allocation occurs. Ordinary current type/set/control fields, physical byte-range separation, initial readiness, malloc provenance and signed room derive the body. Initialized outcome gives header count one/type, set count+1, iterator fields, client readiness/records, retained whole owner/zero prefix, one whole byte allocation/event run and at most 21 source expression events. Actual requested-collection criterion distinguishes TRUE handoff from initialized fields. GC_TRACK/native return, actual context/layout/global histories/collector/error construction, row/destructor/GC_Del, dictionary/allocator/compiler/ABI/source-binary/machine/full runtime and all remaining full-paper obligations remain required. See [NATIVE_GC_BYTE_ACQUIRE_REVIEW.md](NATIVE_GC_BYTE_ACQUIRE_REVIEW.md). All preceding runtime booleans, row statuses and paper flags stay frozen; Goal active.


GC byte context/tracking batch: six modules add 21 roots. Actual owned scalar tracking traces construct bytes for all six expressions. Current tstate->interp and stored gc.generation0 pointer reads precede links; the loaded head is used, with explicit interpreter GC layout offset. Old context/head/tail fields survive SAME allocation/count/header/set-reference/field stores from initial owned fields and full range separation. Ordinary initial state constructs the selected full packet; NULL/TRUE have no tracking suffix. All outcomes retain records/byte projection and at most 29 source expression events; tracked outcome derives one whole byte allocation/event run, birth header/fields/held set count, client readiness, whole owner/client protection and positive tracked link, allowing head=tail. Current neighbor/client separation is physical input, with post-frames derived internally. Conditional field layout does not prove installed ABI/current-tstate atomic/GIL/global list/type/key/alias histories. Actual row/destructor/untrack/GC_Del/free, TRUE collector/error effects and full-paper/runtime obligations remain required. See [NATIVE_GC_BYTE_TRACK_REVIEW.md](NATIVE_GC_BYTE_TRACK_REVIEW.md). Prior booleans, row statuses and both paper flags stay frozen; Goal active.


GC-created actual row batch: five modules add 24 roots. SAME byte GC creation/header/reference/context/track starts the finite current word scan/pred-add row at its derived aligned projection. Whole eight-word owner and borrowed six-word iterator support counter/receiver/prefix frames without a separate payload allocation. The initial physical-state record contains ordinary initial fields/ranges/readiness/provenance/signed room, with no completed history or wanted output. NULL/TRUE start no row; optional row failure distinguishes pending handoffs. All body outcomes retain source projection/refs/outgoing records, owned final fields/header/held count/positive tracked link; normal incoming membership and NULL pointer versus attached failed pointer are derived. Creation<=29 byte expressions, capacity inspections, keys+1 next APIs and 2*inspections+10*next field expressions follow. Normal exhaustion restores the initial set count with two counter expressions and retains header/whole owner before caller iterator DECREF; its scalar byte realization is conditional on a matching phase heap. Full row bulk byte/library/callback realization, type/key/global aliases, descriptor/caller/destructor/untrack/GC_Del/free, TRUE collector/error/ABI/runtime and all remaining paper obligations remain open. See [NATIVE_GC_CREATED_ROW_REVIEW.md](NATIVE_GC_CREATED_ROW_REVIEW.md). Prior booleans, statuses and paper flags remain frozen; Goal active.


## SAME row descriptor survival and caller prefix

Four modules/19 roots now frame arbitrary initial owned word views through
actual GC creation/tracking and the SAME current word row, including the
initial type/destructor fields. Normal caller prefix restores the old set
count before iterator zero-DECREF/type/destructor reads; early failed-add
retains attached set/count+1 until later destructor untrack. Actual final
header/count/pointer/descriptor/whole GC owner/tracked link and six normal
versus four early scalar expression counts are derived. Constructive scalar
byte realization requires a matching phase heap. Callback invocation,
untrack/attached XDECREF/GC_Del/count/free, full row bulk byte/library effects,
global histories and installed ABI binding remain open. See
NATIVE_GC_DESCRIPTOR_HANDOFF_REVIEW.md. Both papers incomplete; Goal active.


## SAME caller to literal untrack and conditional XDECREF

Three modules/16 roots derive actual current node/head/tail fields from fresh
zero-prefix tracking, preserve them through SAME word row/caller and construct
public untrack from ordinary initial equal-or-disjoint neighbor geometry.
Literal selected setiter_dealloc body untracks before reading si_set and its
conditional DECREF: normal skips NULL, early restores old positive set count
once. Iterator zero/type, zero tracking link and whole GC owner survive.
Tracked untrack has nine expressions, body ten normal/twelve early; caller
plus selected body has sixteen scalar byte expressions on a matching phase
heap. Numeric callback/ABI binding, GC_Del/count/free, global histories and
full bulk/library row bytes remain open. See NATIVE_GC_UNTRACK_XDECREF_REVIEW.md.
All previous statuses/booleans preserved; both papers incomplete; Goal active.


## SAME generation count bytes and whole GC lifetime release

Five modules/24 roots recover partial four-byte fields from initialized aligned
word projections. Ordinary initial generation-count cover derives updated
count+1 from actual GC prologue and frames it through SAME creation/word row/
caller/selected destructor. Current zero tracking link and whole owner derive
GC_Del's positive count decrement and one whole byte lifetime release, restoring
old generation/set counts and invalidating the borrowed iterator. The scalar
suffix has twenty expressions plus one release from a matching post-row byte
heap. Numeric callback/current-thread/ABI binding, normal full-client readiness,
whole-row bulk/library bytes, global histories and physical allocator/machine
costs remain open. See NATIVE_GC_COUNT_FREE_REVIEW.md. All prior statuses and
booleans preserved; both papers incomplete; Goal active.


## SAME normal readiness and bulk byte payloads

Four modules/27 roots derive complete current normal client readiness through
SAME caller/selected destructor/GC_Del/whole release. Constructive normal suffix
needs no completed teardown/final ready certificate. Byte zero-memset and
memcpy payloads globally refine the word effects; every owned word read/store/
memset/memcpy run has ordered byte-library realization with all events retained.
Actual method allocation/retirement/call composition into a full byte row,
callback/thread/ABI and installed library/compiler binding, global histories
and machine costs remain open. See NATIVE_GC_CLIENT_BULK_REVIEW.md. All preceding
statuses/booleans preserved; both papers incomplete; Goal active.


## SAME byte/lifetime client row from initial inputs

Three modules/23 roots join actual malloc/rebuild/original-table retirement,
all bulk payload events and SAME iterator field/graph calls on changing current
byte heaps/owners. Actual GC creation starts that row from the initial byte
heap; ordinary-input existence constructs the original word packet internally
and derives its valid byte result. NULL and TRUE remain pending error/collector
handoffs. Normal selected scalar caller/destructor/GC_Del/whole release now
uses an internally derived row heap, with no supplied phase heap, and derives
current client/graph readiness, restored counters and invalid borrowed iterator.
Scope is the existing represented client payload interface. Actual yielded-key/
key reference/hash/equality/callback/dictionary/error/collector effects and
numeric callback/thread/library/allocator/compiler/ABI/source-binary/machine
binding remain open. NEXT: derive those key/reference and lookup effects in
SAME paths, then callback/current-thread binding and all remaining paper gates.
See NATIVE_BYTE_CLIENT_ROW_REVIEW.md. All prior statuses/booleans preserved;
both papers incomplete; Goal active.


## SAME loaded-key reference suffix and following graph call

Two modules/20 roots derive the physical returned pointer from SAME table
scan/field paths, then actual key INCREF; exhaustion clears si_set before
saved-set DECREF and exposes last-reference handoff iff count=1. Initial owned
counter words/signed room/ranges derive post-scan reads; no final reference
certificate is an input. Iterator fields, current graph/client readiness
before handoff and yielded suffix cursor survive. Counter suffixes add two
source word expressions. An ordinary-input constructor starts SAME pred-add
on that updated heap and derives yielded count/ownership through all method
owner changes/partial failures. Initial matched bytes realize the represented
next/reference/call payload without a phase-heap premise. Full finite/GC-created
row integration, native error/deallocator implementation, add-entry/lookup
references, key hash/equality/type/dictionary/caller/global alias/count histories
and native bindings/costs remain open. NEXT: query pre-INCREF, branch DECREF/
retention and lookup temporary references; integrate rows without a duplicate
exhaustion decrement. See NATIVE_ITERATOR_KEY_REFERENCE_REVIEW.md. All preceding
statuses/booleans preserved; both papers incomplete; Goal active.


## SAME query pre-INCREF and graph add branch disposition

Two modules/16 roots place query INCREF before SAME represented add-entry
lookup/client path and derive disposition from the actual stored call.
Existing-key return restores the old count with one DECREF; insertion and
subsequent resize allocation failure retain count+1/ownership and actual
partial writes. Initial counter/range geometry derives post-call reads through
method allocation/rebuild/original retirement; no final reference certificate
is a premise. The SAME call constructs graph source records, all-outcome
binding/refs and normal current graph/client readiness. Initial matched bytes
construct the represented reference/add lifetime payload without a phase heap.
Comparison-error/temporary lookup references and actual hash/equality/type/
dictionary/caller effects remain open, as do augmented finite/GC-created rows,
global histories and native bindings/costs. NEXT: lookup temporary references,
fast paths and restart/error control; integrate rows without duplicate set
exhaustion DECREF. See NATIVE_ADD_KEY_REFERENCE_REVIEW.md. Prior statuses/
booleans preserved; both papers incomplete; Goal active.


## Selected comparison acquisition and ordered return controls

One module/19 roots prove selected save-table/startkey INCREF (three source
expressions) and independent CURRENT callback-return DECREF/control (at most
five). Last reference stops at deallocatorPending. Lookup checks error/table/
key replacement before positive find; add accepts positive before restart
checks. Changed-table restart reads no captured entry; stable zero reloads
mask. Current phase fields and physical geometry derive post-counter reads,
continuation and byte/lifetime payloads without final output certificates.
Entry/type/Unicode selection, comparison execution and acquisition-to-return
coupling, zero deallocator, query comparison-error cleanup and restart/finite/
GC-row integration remain open. See NATIVE_COMPARE_CONTROL_REVIEW.md. All
prior statuses/booleans preserved; both papers incomplete; Goal active.


## SAME entry pointer and type-selected acquisition

Two modules/20 roots construct literal hash/NULL/matching-hash gate with all
repeated reads, actual pointer evidence and decoded-entry dummy exclusion.
Identity returns before type/reference effects. Startkey ob_type is read first;
query ob_type is read only for exact-Unicode startkey. Non-Unicode branches
select SAME saved-table/startkey INCREF, deriving acquired entry pointer,
count+1 and retained ob_type. Both-Unicode remains pending string comparison
before acquisition. Initial conditional owned fields/signed room derive all
prefix choices, at most nine source word expressions and matching valid
byte/lifetime payload without completed outcome/history/phase certificates.
Unicode/rich comparison bodies, return coupling, zero deallocator, query error
cleanup, probe/restart/finite/GC-row integration and native/global bindings
remain open. NEXT: comparison bodies from SAME loaded fields, then coupling
and integration. See NATIVE_ENTRY_TYPE_PREFIX_REVIEW.md. Prior statuses/
booleans preserved; both papers incomplete; Goal active.


## Integer comparison body continuation

Three modules/37 roots in [NATIVE_LONG_COMPARE_REVIEW.md](NATIVE_LONG_COMPARE_REVIEW.md)
prove the literal signed long_compare difference, normalized integer equality,
descending owned four-byte digit reads, exact early/full scan costs and signed
range guards. SAME selected saved-table/startkey INCREF constructs its held
byte heap, frames both operand representations internally and composes the
actual read-only body while preserving the held count. Rich type/slot dispatch,
Boolean singleton ownership/consumption and full callback-to-return coupling
remain open; signed difference is not RichCompareBool's code. All previous
proofs, guards, flags and statuses remain preserved; both papers incomplete.

Workspace full unchanged guarded audit passed at 2026-10-07T10:26:58.966409+00:00 with 544 Lean sources and 5046 declaration roots. All 37 new public roots use only accepted logical axioms; all 5009 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact three new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.


## Normal integer rich EQ continuation

Four modules/42 roots in [NATIVE_LONG_RICH_COMPARE_REVIEW.md](NATIVE_LONG_RICH_COMPARE_REVIEW.md)
compose actual same-type rich code-symbol/long checks, integer body, Boolean
INCREF/consume/DECREF and normal depth/limit entry/leave field effects. Ordinary
initial fields/geometry derive 0/1 equality code and heap/count restoration;
SAME set temporary acquisition/DECREF and original controls compose from the
initial packet. TLS/current-thread/interpreter-pointer acquisition and field/
symbol/ABI/source-binary binding remain unexecuted/unproved. Field payload
bounds exclude those costs; general/Unicode/error/runtime/full-paper gates
remain. Prior proofs, guards, flags and statuses preserved; both incomplete.

Workspace full unchanged guarded audit passed at 2026-10-07T10:52:10.039250+00:00 with 548 Lean sources and 5088 declaration roots. All 42 new public roots use only accepted logical axioms; all 5046 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.


## Current-thread pointer walk and entry composition

Five modules/35 roots in [NATIVE_THREAD_ENTRY_RICH_REVIEW.md](NATIVE_THREAD_ENTRY_RICH_REVIEW.md)
retain the pinned relaxed global current-tstate load (this getter is not TLS),
read SAME selected thread's interpreter after depth increment and derive the
loaded interpreter's limit address. Thread-aware normal integer EQ, SAME set
acquisition/temporary return and actual matching hash/key/type prefix now
compose from ordinary initial owned fields/geometry, deriving original heap/
key count and equality code. Atomic tag remains; no callback no-op or desired
return/frame/trace certificate is supplied. Layout/global/atomic/GIL/ABI/
installed binding, non-normal paths, mathematical key/hash/probe/whole runtime
and all full-paper gates remain open. All previous proofs/flags/statuses stay.

Workspace full unchanged guarded audit passed at 2026-10-07T11:15:12.260093+00:00 with 553 Lean sources and 5123 declaration roots. All 35 new public roots use only accepted logical axioms; all 5088 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact five new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.


## Byte-decoded integer entries and normal frozen lookup

Four modules/46 roots in [NATIVE_INTEGER_PROBE_REVIEW.md](NATIVE_INTEGER_PROBE_REVIEW.md)
connect actual initialized integer size/digit bytes to every entry branch,
SAME thread-aware rich packet, exact partial scans and the complete normal
frozen lookup payload. Actual mask/table reads remain; ordinary initial owned
storage, integer fields/geometry and unused space construct terminating runs
internally. Bounds retain visited positions and integer digit lengths:
13+capacity rounds, 10*(13+capacity) positions and payload at most
1+rounds+sum(visited entry weights37+2*digits for active,37 otherwise).
No completed lookup/scan/comparator/return/budget/frame certificate is an
ordinary existence premise. Full add dummy/freeslot/extra-read and query
hash/placement/graph-type binding, general/error/restart/global/atomic/GIL/
ABI/source-binary/machine/runtime and all paper gates remain open.
Previous proofs, flags and every status stay preserved; both papers incomplete.

Workspace full unchanged guarded audit passed at 2026-10-07T12:05:45.123295+00:00 with 557 Lean sources and 5169 declaration roots. All 46 new public roots use only accepted logical axioms; all 5123 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and every path outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree; original checker, hard-quota and source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Independent immutable checkpoint still required.


## Add-specific integer probing and selected dummy reuse

Four modules/49 roots in [NATIVE_INTEGER_ADD_PROBE_REVIEW.md](NATIVE_INTEGER_ADD_PROBE_REVIEW.md)
construct actual extra sentinel reads and adding=true rich controls, exact
partial scans and complete normal wrapped add probing. SAME freeslot register
is derived as the LAST visited dummy across rounds; a missing-key insertion
selects that inside-table dummy or the terminating unused slot. Ordinary
current owned integer/table data and unused space derive termination and
all payloads internally. Bounds retain integer digits and visited positions:
13+capacity rounds,10*(13+capacity) positions,1+rounds+sum visited weights.
Dummy reuse derives used+1/fill unchanged and four actual current byte/word
payload events, composing with SAME probe. Signed used increment room follows
from current table owned extent and ordinary count/metadata match. Full outer
query acquisition/retention, existing-key suffix and virgin mutation/resize,
post-write decoder/storage/graph histories and hash/type/runtime/full-paper
gates remain. Prior unused-only kernels and every proof/flag/status stay.

Workspace full unchanged guarded audit passed at 2026-10-07T12:28:47.958603+00:00 with 561 Lean sources and 5218 declaration roots. All 49 new public roots use only accepted logical axioms, including the signed used-room root. All 5169 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and every path outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree; original checker, hard-quota and source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Independent immutable checkpoint still required.


## Source attribution correction: pinned add

The freeslot/extra-read add attribution above is retracted. See
[PINNED_INTEGER_ADD_SOURCE_CORRECTION.md](PINNED_INTEGER_ADD_SOURCE_CORRECTION.md)
for fresh immutable primary-source review, kernel target/metadata/read-count
witnesses and four source-flag retractions. The prior variant kernels and
immutable evidence remain preserved. Current pinned entry/scans/query INCREF/
existing return/virgin prefix are constructed separately; the preserved
unused-write/resize model remains applicable. Both papers incomplete.

Workspace full unchanged guarded audit passed at 2026-10-07T13:24:25.393509+00:00 with567 Lean sources/5268 declaration roots. All50 new public roots use only accepted logical axioms; all5218 preceding root axiom sets and prior Lean sources remain preserved, except appended imports/audit roots with original byte prefixes intact. Exact six new sources and current source/claim/paper hashes match the report and pinned compiler commit. Only four cost rows gain appended roots/remaining text; other183 rows, metadata and every status remain unchanged. All24 protected inputs and every path outside the allowed proof/bookkeeping set remain unchanged. Inventory/ledgers and original checker, hard-quota and source-stability guards pass. The supplementary comparison verifies exactly the four documented source-flag retractions on primary/kernel evidence, preserving the matched-rich flag and every other preceding Boolean. Both paper flags remain false. Fresh independent immutable checkpoint required.
