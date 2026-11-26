# Pinned integer hash provider before the same graph add

## Starting evidence and source

Previous goal turn: verified progress. Trusted Stop checkpoint
`20261007T145831Z-b4bed9ed1f93`, commit
`b4bed9ed1f93c3e7168bee8322a32e34e4b789f9`, passed at
2026-10-07T14:58:38.445542+00:00 with 582 sources / 5,343 roots,
atomic capture and all original checker constraints. Both papers incomplete.

Fresh primary reads use immutable CPython 3.9.25 commit
`0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847`:

- [longobject.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/longobject.c):
  `long_hash` has separate sizes -1,0,1. Negative one-digit return tests the
  digit and reads it again when it differs from one. The general loop descends
  through digits, rotates the accumulator, adds a digit, conditionally subtracts
  the modulus, multiplies by sign unsigned and replaces the -1 sentinel. The
  integer type initializer supplies its hash slot.
- [pyhash.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/pyhash.h):
  pointer width at least eight selects 61 hash bits and modulus 2^61-1.
- [object.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/object.c):
  non-null `PyObject_Hash` dispatch reads the object type and the hash slot
  twice, then returns the selected function's result.
- [cpython/object.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/cpython/object.h):
  the conditional pointer8/header24 layout places `tp_hash` at type+120.
  Installed structure layout and address-to-code binding remain unproved.
- [setobject.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c):
  the non-Unicode `set_add_key` path calls the hash provider, rejects -1,
  then supplies the returned hash to add-entry. It reads no Unicode hash cache.

## Five modules / 38 roots

- `PythonLongHashArithmetic` (21 roots) models the literal 64-bit wrapped
  left shift before masking and OR, rather than replacing that expression
  by an assumed modular answer. The split rotation and range are proved;
  digit addition cannot overflow and one subtraction suffices. A descending
  Horner loop equals the represented magnitude modulo 2^61-1. Actual unsigned
  sign multiplication, sentinel replacement and signed cast derive the
  mathematical integer hash. Small paths, signed32 digit casts, signed64
  size negation and every bounded loop decrement are proved safe.
- `NativeLongHash` (eight roots) constructs every supported body from
  ordinary initialized owned size/digit bytes and normalized representation.
  Its same descending scan produces the arithmetic hash and an actual owned
  read packet. The result is the hash of the CURRENT byte-decoded query,
  signed64-valid and never -1. The negative one-digit path retains its second
  read when selected. Exact body payload count is `pythonLongHashReadCount`.
- `NativeLongHashDispatch` (five roots) uses ordinary object/type/slot owned
  fields and nonzero object/type/code symbol to construct the non-null dispatch
  and actual body. Both slot occurrences remain. Its packet preserves the
  heap and has exactly three dispatch reads plus the body reads.
- `SourceNativeIntegerHashProvider` (three roots) adds the actual non-Unicode
  gate and successful hash return. The derived result sets the query hash in
  the probe parameters. It has exactly four prefix reads plus body reads,
  at most 7+abs(size) payload events, preserving digit-dependent cost.
- `SourceNativeIntegerHashedGraphAdd` (one root) internally constructs this
  provider before the SAME native query/probe/mutation/resize and stored source
  call, graph event and updated current receiver record. Initial physical
  geometry is transported internally to the derived hash parameters. Its
  complete ordered atomic packet is provider reads followed by the prior add
  payload; source outcomes/costs, current normal invariant, exact membership
  and other receivers' logical key frames stay coupled to that result.

The final ordinary root is
`LNF.Reducible.nativePinnedIntegerHashedGraphAdd_exists`.
It has no supplied query-hash agreement, completed hash/probe/call, desired
output/frame/packet or budget certificate. Initial cached-hash placement and
record invariants use the proved mathematical `pythonLongHash` function.
Initial fields describe current ownership, normalized bytes, typed comparison
profile, counters, table and ordinary receiver/history invariants.

## Scope and next gate

The proof retains the existing conditional upstream integer/code/layout
profile: supplied non-null hash-slot identity selects the pinned modeled body.
It does not certify installed code pointers, compiler/source-binary/ABI,
universal pointer/digit widths, general labels/subclasses, type-ready/null-slot /
hash-error callbacks or Unicode cached hashing. General prototype labels are
not restricted by this conditional theorem.

Current physical fields and type/code identity for this call remain ordinary
inputs. Current hash-slot/type/global allocation and reference histories for
every mapped client across successive calls still need proof; the logical
graph key frames do not provide those physical frames. Physical dictionary /
method dispatch and complete finite/GC source caller composition remain open.
Allocation failure still denotes the retained partial insertion before pending
NoMemory construction, rather than a completed interpreter error return.

This is an exact memory payload and functional arithmetic proof. The existing
`SourceSetCallCost` keeps its same lookup/resize counters; hash read events are
reported separately and included before add in the actual atomic packet.
No arithmetic/local control/call, literal resize coordinator, installed
library/allocator/GIL/atomic/machine runtime or constant-time integer hash is
silently charged by those memory event counts. Digit dependence remains.

Next: derive current hash-slot/type/owned fields across the shared receiver
allocation and reference history, then compose the SAME complete finite/GC
source caller packets and physical dictionary/method dispatch. All prior
seed/header/later-stage/backend Delta, consistent d/asymptotic/correctness /
correction/empirical/full-paper gates remain, reducible first.

## Verification

Focused final construction passed 513 local dependencies under exactly
Lean 4.35.0-rc3, commit `470d5ce1400764999581fd26d5d72b00d990b0f4`.
All 38 new public roots are registered. Full unchanged checker, preservation
comparison and fresh immutable checkpoint follow. All prior proofs, baseline,
counterexamples and four explicit source-flag retractions remain preserved.
Only four cost rows append roots/remaining; every status is unchanged.
Both paper flags remain false; Goal active.


Full unchanged guarded audit passed at 2026-10-07T15:15:35.750623+00:00:
587 Lean sources / 5,381 declaration roots. All 38 new public roots use only
accepted logical axioms. Preservation comparison passed: all 5,343 preceding
axiom sets and Lean sources remain unchanged, except appended imports/Audit
with original byte prefixes intact. Exact five new sources, current source /
claim/paper hashes and compiler pin match. All 24 protected original inputs
and every path outside the allowed proof/bookkeeping set remain unchanged.
Only four cost rows append roots/remaining; other 183 rows, metadata and every
status remain unchanged. All previous Booleans, the correction record and four
false source-flag retractions remain. Original checker, hard quotas, source
stability and inventory/ledgers pass. This comparison supplements the original
checker. Both paper flags false; Goal active.

Periodic immutable snapshot 8c585fbb739c correctly rejected 23 unregistered
in-progress theorem declarations. Its actual audit log was read and remains
preserved. All 38 new roots are registered in the passing state. No checker
or resource guard changed. Fresh independent immutable checkpoint requested.


Independent immutable checkpoint 20261007T151717Z-cee96cc1ef7f, commit
cee96cc1ef7f817e6b89db4e97ad6a759f845072, passed at 2026-10-07T15:17:24.439009+00:00:
587 sources / 5,381 roots, atomic capture and every full original checker
constraint. All 38 new hash-provider/hashed-current-graph roots and preceding
proofs remain preserved. The rejected in-progress snapshot remains retained.
Both paper flags false; Goal active. Trusted Stop captures final documentation.

The next same-execution current field stage is recorded in
[PINNED_INTEGER_CURRENT_TYPE_BANK_REVIEW.md](PINNED_INTEGER_CURRENT_TYPE_BANK_REVIEW.md).
Actual protected byte/owner frames now derive current query and every final
active key's normalized type/hash/rich fields. Whole shared registry, current
reference/Boolean/thread room, next-call geometry and caller/runtime gates remain.
