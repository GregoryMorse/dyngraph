# Same physical two-bank dual: actual success and failure paths

Candidate batch34 in eleven modules: RawPut3, RawControlPut4, CounterRecord2,
DualGuard2, DualSuccess4, DualAfterPut5, Dual4, EraseRetention1, EraseBoth4,
CapturedDual3 and DualResult2. Require accepted/validated put-retention569/2941 first.
Expected2975 checks/282 fresh current modules/666-source closure/384 pinned
cached dependencies. All271 predecessor sources
must remain unchanged. Preflight is not acceptance: require literal types,
allowed axioms and fresh combined kernel replay including imports on pinned
Lean4.35.0-rc3 under the unchanged resource limits.

RawPut reuses the actual181-operation incoming/payload preparation, derives
bank readiness and payload equality, executes BankPut.profile and adapts the
returned bank state. It omits returned-counter recording; the complete physical
control state retains all four private counters. RawControlPut adds actual
outer refresh, proves complete state equality with SAME PhysicalControl.put
core and unchanged private counters for Stable operands, and charges its actual
stage sum. Neither stage is a cost-only alternative to the real put.

DualGuard uses the actual existing pair guard on saved packet(true).answerTag
and literal zero, at most15 selected operations. The returned Boolean is proved
equal to the physical controller's test. No success outcome is supplied as a
runtime input. CounterRecord executes the existing selected counter recorder,
at most12, preserving the physical core, cache and owned words.

On failure the dual program returns raw put without changing private counters.
On success it actually records new-bank counters before invoking actual old-bank
enclosing erase. The packed erase equality preserves the newly recorded words.
The final candidate theorem couples this SAME actual program to the complete
PhysicalControl.dual state AND accepted Boolean, cache, owned output input and
its selected operation charge. Both branches include the actual guard and one
branch-choice charge. No counter-invariance assumption, free restoration, changed
physical failure state, extra CPU words or heap save/restore is introduced.

The erase suffix is factored at its actual captured-state boundary, before
instantiating the recorder result. This avoids large kernel conversions while
preserving the same program, state, outcomes and charges; it adds no runtime
input contract and changes no resource limit.
The branch proof likewise factors over an arbitrary checked result, then
instantiates the SAME actual native guard and its proved Boolean/count. This
does not supply a success result or charge as a runtime input.
The tagged result/cost composition is proved once over arbitrary actual results
before either branch instantiates it. The public run still executes its guard
and selected branch; its complete state/outcome/ownership/charge statement is
unchanged in meaning. This is proof factoring, not a different procedure.
The top-level dual, packet-captured dual and second erase use the same generic
cost-prefix composition at their actual first-result boundaries. Their public
state/outcome/ownership/charge statements and operation order remain unchanged.

The retained key/value ABI is the existing owned argument.capacity/initialized
pair, input.value/input.next. The two words are read by the actual producer; no
future InputRep, payload equality, output state or charge is a runtime argument.
CapturedDual actually executes RecordCapture before Dual.run, then proves SAME
PhysicalControl.dual state/outcome for the actual entry packet(false).key/value,
cache, updated output ownership and12+actual dual charge. This discharges the
record-capture/dual composition itself; the surrounding load/missing guard and
full transfer/drain plus binding at every real client remain open.

EraseRetention proves actual erase output ownership preserves frame, packet,
limit, value and next, despite conditionally changing fuel. EraseBoth executes
actual old-bank then new-bank enclosing erase, with readiness derived after the
first call. Its theorem targets SAME PhysicalControl.eraseBoth full state,
cache, conditional output ownership and the sum of the two actual selected
charges. The second call uses the actual first output input, with no assumed
caller-field preservation. Acceptance is the physical operation's constant true.

Boolean choices/continuations still use the inherited abstract control level;
their common-word storage/dispatch is not proved by this batch.85 CPU words
remain unchanged and are not simultaneous total RAM. transfer/drain,
all remaining controller branches, SAME Core/Step/initialized History, graph
frame/limit/key/scratch binding, source/control construction, all allocation and
lifetimes, total RAM, graph expectation and final manuscript/table/whole-source/
CI/public-artifact/referee/Palomar gates remain open. Selected operation counts
are not CPython latency or the expected suffix-runtime theorem. No Python or
runtime-table changes. No original full deliverable is closed by a draft.
