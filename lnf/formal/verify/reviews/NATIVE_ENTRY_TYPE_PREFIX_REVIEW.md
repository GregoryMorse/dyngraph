# SAME entry pointer, identity/type tests and comparison acquisition

Initial verified immutable Stop checkpoint 20261007T094205Z-001957430cdc,
commit 001957430cdc07764ba5ee9c4625006bee8b36da: 539 sources/4989 roots.
Previous turn: verified progress; its 19 comparison-phase/control roots
independently passed immutable Stop. Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## Pinned source and physical profile

The pinned [set lookup/add source](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c)
tests hash/NULL, matching hash and pointer identity before the type checks and
temporary reference. [PyUnicode_CheckExact](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/unicodeobject.h)
uses Py_IS_TYPE; the existing ordinary object-header profile reads ob_type at
offset eight. Its symbol address/layout remains a physical input; installed
source/binary/ABI binding is unfinished. Primary immutable sources were
reviewed through web tools.

## Actual gate reads retain source order

SourceNativeSetProbeGate constructs the single-entry gate from current owned
initialized hash/key words. Zero hash/NULL returns unused after two reads.
Nonzero hash mismatch uses two hash expressions and no key expression; zero
hash/non-NULL mismatch retains the intervening key read. Matching hash obtains
the actual key pointer, with three expressions for nonzero hash and four for
zero hash. Every repeated source expression is retained. Memory stays on the
SAME heap and gate events are at most four.

The inspected pointer has actual owned hash/key read evidence. Valid decoded
entry and query hash-word exclusion of the dummy sentinel derive that a
matching nonempty pointer is not dummy. This uses the preserved codec and
works for arbitrary vertex universe; it does not assume a desired returned
pointer or injectivity of decoded values.

## Type reads select SAME temporary-reference body

SourceNativeSetProbeEntryPrefix composes that gate with identity/type tests.
Identity returns before type/reference effects. Otherwise startkey ob_type is
read first. A non-Unicode startkey skips the query type read; a Unicode
startkey loads query ob_type. A non-Unicode second operand selects the SAME
save-table/startkey INCREF body as the first non-Unicode branch.

Both exact Unicode types stop at unicodePending before fast string comparison
and before temporary acquisition. Rich comparison stops at comparePending
after actual table capture/INCREF. The acquired pointer is proved to be the
pointer from that SAME entry. Count+1 and its loaded ob_type survive the
counter update. Pending string and rich comparison bodies remain explicit.

Ordinary initial conditional owned entry/type/table/counter observations,
valid active-pointer profile and signed room construct every prefix choice.
No completed prefix, selected outcome, output/type choice or byte-phase heap
certificate is an existence input. The conditional fields omit required reads
in dead source branches; unobserved ghost values do not become initialized
observations. The total prefix has at most nine source word expressions and
constructs its represented byte/lifetime payload with matching intermediate
heaps and valid final bytes. These are source expressions, not machine loads
or complete comparison cost.

## Remaining and next job

NEXT: execute Unicode fast comparison and/or rich-comparison dispatch/body
from SAME current loaded type/header/operand fields. Couple temporary
acquisition to return heap/count/code; execute zero deallocator and query
comparison-error cleanup. Compose entry prefixes and return controls into
current probes with restart termination, then augmented finite/GC-created
rows without duplicate exhaustion DECREF. Hash/type/dictionary/caller/global
histories, symbols/thread/collector/error/ABI/library/allocator/compiler/source-
binary/machine/amortization and all prior seed/header/later-stage/backend/
cost/correctness/correction/empirical gates remain unfinished. Both papers
incomplete; Goal active.

## Audit

Two modules/20 public roots registered. Only four cost rows gain appended
roots/remaining text; other 183 rows, metadata and every status are preserved.
Five precisely scoped runtime flags added; all preceding booleans remain.
Both focused guarded builds passed.

Workspace full unchanged guarded audit passed at 2026-10-07T10:01:23.851330+00:00 with 541 Lean sources and 5009 declaration roots. All 20 new public roots use only accepted logical axioms; all 4989 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact two new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.


Independent immutable checkpoint 20261007T100442Z-62c1bd896846, commit 62c1bd896846f7d1978059dbc3b09308d08ac84d, passed at 2026-10-07T10:04:48.890302+00:00 with 541 sources/5009 roots, atomic capture and every full original checker constraint. All 20 new roots are independently confirmed. The preceding periodic snapshot captured sources before audit registration and correctly failed for unaudited declarations; failed evidence remains preserved. Both paper flags remain false. Trusted Stop captures final turn documentation.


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
