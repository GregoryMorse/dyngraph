# Full-period probing and bounded lookup

## Scope

This batch continues the SAME upstream CPython 3.9.25 frozen-key probe
control and wrapped-word model in `PYTHON_SET_MUTATION_PROBE_REVIEW.md`.
The reviewed source remains pinned to commit
`0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847`. No container or probe schedule is
substituted. Installed vendor-source/patch binding and complete source-blob
identity remain unverified.

The new result derives the formerly open full-period, lookup-existence and
outer-round facts. It remains a source-control/word/decoded-array theorem.
Integer hash/equality implementation, valid-hash/type/identity/cache/placement
and heap frames, callback errors/mutation, allocation/GC, machine time and
whole prototype/runtime refinement are not completed by this batch.

## Exact return times

`PythonSetProbePeriod.lean` defines the computed recurrence
`G(0)=0`, `G(r+1)=5*G(r)+1`. Its kernel proofs derive

- `5^r = 4*G(r)+1`;
- `G(a+b)=G(a)+5^a*G(b)`;
- `G(2*r)=2*G(r)*(2*G(r)+1)`;
- parity of `G(r)` equals parity of `r`;
- `2^k` divides `G(r)` exactly when it divides `r`.

The last fact follows by induction on `k`: the even case cancels the factor
two and an internally proved odd coprime factor; the odd case excludes both
divisibilities. It is not an assumed valuation or period certificate.

For the literal affine step, the natural iterate from `x` equals
`x+G(r)*(4*x+1)`. The odd-factor argument therefore derives that a return
to `x` modulo `2^k` occurs exactly at multiples of `2^k`. Any two iterates
with indices below `2^k` are distinct modulo capacity. Their computed list
is duplicate-free and has exactly capacity many in-range entries. A finite
cardinality argument derives that EVERY slot is reached within those steps.
No empirical orbit test, desired coverage or alternative randomization
assumption is used.

## SAME wrapped source states

`PythonSetProbeTermination.lean` binds those mathematical residues to the
existing literal right-shift, unsigned-wrap and AND-mask state update.
The preceding modulus-decode theorem is used under ordinary word/table
width bounds. After thirteen warmup updates of a 64-bit perturb word, the
same source state has zero perturb and retains its in-range index. The
proved affine coverage applies from that actual warmup state.

An unused slot thus causes a source block return at some step below
`13+capacity`. Earlier matching active slots are still allowed to return
first. Induction on the literal guards constructs an actual finite probe
run before that point. A separate theorem bounds EVERY existing source
run at the same stop point. Neither an accepted lookup nor a desired
round/cost quota is supplied. The resulting bounds are

- rounds `<= 13+capacity`;
- inspected slots `<= 10*(13+capacity)`;
- equality API calls `<= inspected slots`.

The complete examined-position trace retains its last returned index.
An unused return is exactly an empty entry. An active return supplies an
actual active entry with matching cached hash and an identity or value
equality hit. These facts support the next literal slot-write job; they do
not yet prove absent/present agreement with the whole logical key set,
which requires the placement and cache/identity invariants.

## Decoded arrays and derived unused space

`SourceSetProbeLookup.lean` projects the SAME probe entry array to the
preceding empty/dummy/live-key slot representation. Its indexed getter
decodes the memory read. Lists are finite array representations here;
their Lean traversal time is not charged as a replacement implementation.
All reads are proved in range, so the out-of-range default is never used
in an actual represented run.

Unused space is derived from fill/count metadata and the matching computed
mutation history, using the preceding metadata-validity proof. It is not
provided as an unexplained termination/output certificate. For ordinary
power-of-two capacity fitting the signed size range, lookup existence and
all-run bounds follow, together with in-range accesses and no overflow in
the consecutive-window guard addition.

With `P` the internally computed historical peak used count for that SAME
set, the previous allocation bound derives

- rounds `<= 21+8*P`;
- inspected slots `<= 210+80*P`.

This is a per-lookup bound. The actual graph-object/history/heap realization
and complete chronological caller charges still need refinement. No
constant-time lookup, current-degree density or whole graph-size runtime
claim is inferred from it.

## Verification and next job

Three modules register 40 new public roots. Focused guarded verification
passed through `SourceSetProbeLookup` for 297 dependencies under Lean
4.35.0-rc3. The full original guarded checker passed on 2026-10-06 at
19:51:28 UTC with 360 sources and 3463 roots. All 40 new and prior correction
roots are present with accepted axioms only. Current Lean, claim and paper
digests match; inventory and both ledgers agree.

Four cost rows gain only roots and scoped remaining-work evidence. Their
statuses, all 183 other rows, original manuscript/algorithm/checker hashes
and preserved corrections/counterexamples remain unchanged. Both paper
flags remain false and the persistent Goal remains active. The trusted
per-turn Stop hook will audit the completed state.

NEXT: use the SAME actual terminal lookup indices for successful/missing
add/discard slot updates. Derive placement/key/cache invariants and logical
lookup agreement through the literal resize/clean-insert/rehash program and
actual graph-object histories. Account for concrete integer hash/equality,
word casts and remaining dictionary/sort/interpreter costs. Preserve the
same source traces and all prior later-stage/backend/correctness obligations.

Subsequent indexed mutation and logical lookup batch: `PythonSetProbePlacement`, `SourceSetProbeMutation` and `SourceSetProbeInvariant` register 58 roots. Actual unused returns derive physical no-hole routes. The SAME indexed active/dummy writes preserve key/cache/object-value, placement and uniqueness from empty birth; lookup verdicts and add/discard key-set changes follow internally. Exact count changes agree with metadata branches for non-resizing operations, and unsigned resize-guard multiplication is explicit with derived no-wrap bounds for valid tables with at most 61 index bits. These array/control results retain the pre-resize handoff; literal clean insertion, complete rehash/allocation/history/heap and concrete integer/vendor binding remain open. See [PYTHON_SET_INDEXED_MUTATION_REVIEW.md](PYTHON_SET_INDEXED_MUTATION_REVIEW.md). Neither paper nor the Goal is complete.
