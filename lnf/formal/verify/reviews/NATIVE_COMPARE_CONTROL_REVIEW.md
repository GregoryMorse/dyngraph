# Selected comparison reference bodies and ordered return controls

Initial verified immutable Stop checkpoint 20261007T092037Z-b5fe3738176f,
commit b5fe3738176ff4f41524155fa1fbe2fd57088d9f: 538 sources/4970 roots.
Previous turn: verified progress; its 16 add-reference roots independently
passed immutable Stop. Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## Source control order

The pinned [set lookup/add source](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c)
saves the table and increments startkey before comparison, then decrements it
afterward. Lookup checks error and table/key replacement before accepting a
positive comparison. Add accepts a positive comparison before checking for
replacement. A changed table skips the captured-entry read; stable zero
comparison reloads the mask. Primary source was re-read through web tools.
Installed source/binary/ABI and callback implementation remain unverified.

## Two physical phases with an explicit callback boundary

SourceNativeSetCompareControl proves the selected save-table read followed
by current startkey INCREF: three source word expressions and count+1. Its
existence inputs are ordinary current owned table/counter fields and signed
room. Actual entry/type/Unicode tests selecting this body remain required.

The independent return phase starts from CURRENT callback-return count and
owned header/conditionally live captured-entry fields. The callback may have
changed table, entry and counts. These are physical phase inputs; coupling
them to a constructed comparison execution from the acquisition heap remains
open. No original-count restoration or callback no-op is asserted.

Literal DECREF comes first. Count one produces zero and deallocatorPending,
with no following control reads. The deallocator's actual effects and return
must be established before resuming C control. A nonzero decrement then uses
the exact source branch order. Initial physical counter/header/entry separation
derives every needed field read through that actual counter store.

For lookup, negative comparison has no table/key/mask reads. Nonnegative
comparison loads current table, then captured entry only if table is unchanged.
Either replacement restarts; stable positive finds; stable zero reloads mask
and continues. For add, positive finds immediately and negative targets error;
zero alone performs those restart/next checks. Dedicated theorems establish
the different positive-return read traces.

Constructors derive the continuation and actual events from current phase
fields, with no final decision, output, observed-after-store or complete return
trace certificate as a premise. The return phase has at most five source word
expressions including the two counter expressions. Byte/lifetime realization
retains every event and derives intermediate/final matching heaps. Its ordinary
return-state constructor also derives valid final bytes. These expression
counts exclude callback/deallocator/compiled-machine costs.

## Remaining and next job

NEXT: derive literal entry hash/NULL/identity and owned PyUnicode_CheckExact
type tests selecting SAME startkey, then rich-comparison implementation and
acquisition-to-return heap/count/code coupling. Zero deallocator, comparison-
error query cleanup, restart recursion/termination, hash/equality/type/
dictionary/caller/global histories and augmented finite/GC-created rows remain.
The frozen-key probe/add/row interface has not been replaced by a complete
callback execution. Prior thread/collector/error/ABI/library/allocator/compiler/
source-binary/machine/amortization and all seed/header/later-stage/backend/
cost/correctness/correction/empirical gates remain unfinished. Both papers
incomplete; Goal active.

## Audit

One module/19 public roots registered. Only four cost rows gain appended
roots/remaining text; other 183 rows, metadata and every status are preserved.
Five precisely scoped runtime flags are added; preceding booleans stay frozen.
Focused guarded build passed.

Workspace full unchanged guarded audit passed at 2026-10-07T09:38:43.831171+00:00 with 539 Lean sources and 4989 declaration roots. All 19 new public roots use only accepted logical axioms; all 4970 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact new source matches the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.


Independent immutable checkpoint 20261007T094028Z-1b439e3b4bec, commit 1b439e3b4bec7ce35ec644fa3a0e193e97cd046c, passed at 2026-10-07T09:40:34.765478+00:00 with 539 sources/4989 roots, atomic capture and every full original checker constraint. All 19 new roots are independently confirmed. The preceding periodic snapshot captured the source before audit registration and correctly failed for unaudited declarations; failed evidence remains preserved. Both paper flags remain false. Trusted Stop captures final turn documentation.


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

Workspace full unchanged guarded audit passed at 2026-10-07T10:01:23.851330+00:00 with 541 Lean sources and 5009 declaration roots. All 20 new public roots use only accepted logical axioms; all 4989 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact two new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.
