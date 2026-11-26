# SAME query pre-INCREF, branch disposition and graph add

Initial verified immutable Stop checkpoint 20261007T090024Z-330c58d199f0,
commit 330c58d199f00a5035b77a4927cea648df094428: 536 sources/4954 roots.
Previous turn: verified progress; all 20 iterator-reference roots independently
passed immutable Stop. Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## Source order and distinct failures

The immutable [set_add_entry source](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c)
increments the query reference before lookup. An existing-key return decrements
it; insertion retains it even if the later resize fails. Comparison error has
its own decrement path. The primary source was re-read through web tools;
installed source/binary/configuration binding and a full blob digest remain
uncertified.

The existing frozen-key client lookup does not execute comparison callbacks
or comparison errors. Its failure outcome is insertion followed by resize
allocation failure. This batch preserves that distinction; it does not give
all native failures an invented common reference disposition.

## Initial counter fields construct the actual suffix

SourceNativeSetAddReference classifies disposition from the SAME actual stored
call, rather than from an assumed wanted branch. Query INCREF runs before
that client's current lookup/mutation/resize path. Ordinary initial owned
positive signed-safe count and physical protection of all mapped clients and
scratch are inputs. A generic protected counter theorem preserves every
current receiver's word fields/readiness.

Actual current method frames retain the acquired count and counter owner
through body stores, table allocation/rebuild and captured old-table retirement.
The existing-key branch reads that internally derived count+1, decrements it
once and restores the old positive count without zero-deallocator handoff.
Inserted-key and subsequent resize-failure branches perform no matching
decrement and retain count+1 and ownership. Failure retains the actual partial
insertion. Counter expression charges are two before every represented add
and two only on existing-key return; they are not machine load counts.

No post-call counter, frame, output, completed method or desired readiness is
an ordinary-input existence premise. The original client call retains its
actual state-dependent allocator, lookup/path, result and cost. Normal current
receiver readiness follows after the optional reference suffix. Initial
matched valid byte representation constructs the combined reference/client
byte-library/lifetime payload, deriving every intermediate heap and owner list.

## SAME graph event and result

SourceNativeGraphAddReference constructs the source event/record from that
SAME client call after pre-INCREF. Initial current graph reference, source
record and native binding determine the selected receiver. Final scalar count
changes preserve actual native records, so native/source binding and graph
references remain on every represented outcome. Normal final full graph/client
readiness is derived. Ordinary-input graph and byte constructors derive the
packet, final count/ownership and complete represented byte payload without
a supplied completed call or phase byte heap.

This augments the existing client add interface. Hash/equality/type/dictionary
and native error/callback implementations remain required. Earlier whole
iterator/GC-row theorems retain their interface; full row integration must
include these method and iterator references and consume exhaustion DECREF
exactly once.

## Remaining and next job

NEXT: bind lookup startkey temporary INCREF/comparison/DECREF, type/identity
fast paths and source restart/error decisions on SAME current heaps. Derive
actual hash/equality/type/dictionary/caller effects, integrate augmented finite/
GC-created rows, and derive global alias/count/signed-room histories. Callback/
current-thread/GIL/context, TRUE collector/error construction, debug/tracing,
ABI/library/allocator/compiler/source-binary/machine costs and amortization
remain. All prior seed/header/later-stage/root/LCA/sort/snapshot/transaction/
DFS/cache/backend Delta, consistent d/arithmetic/correctness/correction and
empirical gates remain unfinished. Both papers incomplete; Goal active.

## Audit

Two modules/16 public roots registered. Only four cost rows gain appended
roots/remaining text; other 183 rows, metadata and every status are preserved.
Six precisely scoped runtime flags are added; preceding booleans stay frozen.
Both focused guarded builds passed.

Workspace full unchanged guarded audit passed at 2026-10-07T09:18:09.882030+00:00 with 538 Lean sources and 4970 declaration roots. All 16 new public roots use only accepted logical axioms; all 4954 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact two new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.


Independent immutable checkpoint 20261007T091935Z-43e2d6f41691, commit 43e2d6f41691227e452c72c555f800a524161e12, passed at 2026-10-07T09:19:41.805901+00:00 with 538 sources/4970 roots, atomic capture and all full original checker constraints. This independently confirms all 16 new roots. The preceding periodic snapshot captured the new sources before their audit registration and was correctly rejected for unaudited declarations; its failed evidence remains preserved. Both paper flags stay false. Trusted Stop captures the final turn documentation.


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

Workspace full unchanged guarded audit passed at 2026-10-07T09:38:43.831171+00:00 with 539 Lean sources and 4989 declaration roots. All 19 new public roots use only accepted logical axioms; all 4970 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact new source matches the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.
