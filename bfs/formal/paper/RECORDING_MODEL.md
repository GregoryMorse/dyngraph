# Complete canonical recording and verifier client bound

This closes the shared static-recording client-cost dependency of
`LEX:prop:verify` / `LEX:thm:complexity`, within S01.model, S02.interfaces
and S03.cost/maintenance. It does not prove dictionary-internal expected
time, the complete dynamic suffix-sensitive bound or whole-paper verification.

## Actual procedure, not an assumed cheap recorder

`PaperRecordingRecord.record` runs actual graph measurement, root-isolating
initialization, named indexed replay and heap/member extraction. Each stage
is a costed program with exact result equality to its existing reference.
`PaperRecordedVerifier.check` then calls the already checked
`PaperVerifierSurface.finish`. `same_acceptance` proves exact equality with
the full `CandidateCertificate.check`, including IDs, complete leaf/rest maps,
null values and residue multiplicities. No correct next state, terminating run,
grouping-size invariant or total-cost bound is supplied by the caller.

The input order is replay-valid, exactly as `prop:verify` assumes. This card
does not add independent alleged-order recognition as a prerequisite. The
correctness of all returned states/history comes from the existing derived
initialization/replay/certificate chain, through exact same-result equalities.

## Explicit standard client model

The [existing meter](PaperVerifierMeter.lean) records scalar/control/record
words and indexed dictionary requests separately. All indexed reads/writes
are charged as requests, including link fields, owner/cell indices, certificate
heap access and adjacency-row lookup. Adjacency access means an indexed input
graph row handle; it is not an arbitrary uncharged user callback.

Fixed-size tagged records and input lists are shared by reference. Closed
straight-line arms receive explicit fixed word allowances; recursive calls
add their executed work. Initial empty/default dictionaries have constant
construction, not a universe scan. Updates of extensional function stores
give the standard mathematical ADT state semantics, not the runtime of nested
Lean/Python functions or persistent host objects. Labels/handles/scalars are
atomic bounded words. The finite call needs word room for its input fields,
fresh handles and counters; the global dynamic word/address convention remains
open. Meter counters and old selected-charge fields are ghost accounting.

`units = words + requests` bounds client work and request volume by assigning
one token per request. This is **not** the hashing expectation theorem.
Dictionary-internal costs still require the standard law and the same-program
expectation lift with the manuscript's exact quantifiers. No compiler, ABI,
interpreter or concrete host-allocation proof is required by this model.

## Every traversal is paid for

| Actual client | Exact checked result and allowance |
| --- | --- |
| Closed unlink/insert/move | Same stores as `IndexedLinks.run`, at most 128/128/256 units |
| Member move/erase/insert/prepend | Same actual indexed stores; at most 512/256/256/256 units |
| Transfer and seeding | Structural loops over the actual member lists, including call/control words |
| Named focus and pop | Indexed queries and closed edits; no member-list or universe scan |
| Stable grouping | Actual dictionary accumulator, key reversal and every bucket reversal; at most `2048*(input_length+1)` units |
| Grouped certificate refinement | Exact `CertificateSweep.refine` state, at most `16384*(neighbors_length+1)` units |
| Actual advancing pivot | Exact `CertificateAdvance.advance` state, at most `32768*(neighbors_length+1)` units |
| Root initialization | Exact `InitialState.create` state/done index, at most `8192*(n+1)` units |
| Named replay | Exact `NamedReplay.replay` result, at most `262144*(order_length+rowWork+1)` units |
| Heap/member extraction | Universal same-program normalization of the actual reader counter, including failed reads |

Grouping derives key uniqueness and total bucket mass from the **computed**
accumulator. The keys have total length at most the input; bucket reversal
traverses exactly one member per input entry. No pre-grouped data, already
grouped fringe or scan-multiplicity field is assumed. Each graph-neighbor
lookup is charged even when its owner is absent and it emits no group entry.

Extraction's cost bridge is explicit:
`PaperRecordingExtract.read_refines` proves, for **every** heap, member store,
fuel and handle, exact result equality and at most 128 times the old read
counter. Thus the counter is not silently promoted to a complete cost.
The graph/certificate invariant then bounds it. It is a conclusion about
the constructed recorder state, not a caller promise that extraction is cheap.

`PaperRecordingRecord.record_correct_units` derives an actual canonical tree,
its replay equivalence, stored weight at most `3*n+2*m+3`, and at most
`2097152*(n+m+1)` client units for the SAME recording procedure. The graph's
closed finite vertex set and duplicate-free adjacency rows derive the row
mass bound; a desired linear recorder total is not an input contract.

## Full verifier composition

`PaperRecordedVerifier.correct_client_bound` proves both exact full acceptance
and at most `4194304*(K+1)*(n+m+1)` total client units, **including recording**.
The only size promises are the manuscript's input bounds: candidate stored
weight and supplied map/residue rows are at most `K*(n+m+1)`. These constrain
the supplied input, not the desired output or running time.

`checked_recoveries` begins with successful acceptance of that full procedure
and directly supplies the costed recovered order, any specified-time partition
and exact implicit slice hierarchy. Their previous allowances remain
`512*nodes`, `2048*stored_weight` and `384*nodes`; order/fringe requests are
proved zero. Recording, acceptance, costs and recoveries are now composed;
there is no separate cheap-recorder contract or adjacent-procedure gap here.

This recorder intentionally traverses the entire input graph: its target is
the static O(n+m) verifier. It is not substituted into the dynamic updater
and assigned a suffix-sensitive bound. The indexed edit/grouping/replay
primitive meters are reusable in the remaining dynamic accounting.

## Evidence and diagnostic policy

Accepted recording attempt 05 checks 408 source-bound modules / 2,201 theorem
declarations, including 51 new declarations in ten new modules. All 52 paper
modules compile afresh. Only 356 unchanged migrated dependencies reuse objects
from the successful full-fresh interface baseline 01, with exact source and
all three object hashes checked. Fresh imported-kernel replay includes the
full verifier root and both generated type/axiom roots. Allowed axioms remain
only `propext`, `Classical.choice` and `Quot.sound`.

The frozen `evidence/recording_audit_driver_v1.py` changes only compile-error
collection: independent branches continue for diagnostics, failed dependents
are skipped, and **any** failure prevents type/axiom/kernel stages and a pass.
It also asserts every required module compiled. All code outside that loop,
including source hashes, module/line/admission guards, warning-as-error,
resource caps, allowed axioms and fresh kernel replay, is byte-identical to
the prior driver. Its separate hash is bound in every launch/result receipt;
the old driver and old receipts are unchanged.

Attempts 01-04 stopped on proof-script let/pattern normalization, unused
section variables and one unused simp argument. No statement was weakened
or linter disabled. First/final code-only source ZIPs and intermediate changed
proof bytes preserve every input. No build caches or manuscript copies were
retrieved. The five prior whole-claim closures remain unchanged. The verifier's
full expected-time clause still awaits the justified dictionary law; unit
requests are not relabelled as expected time.
