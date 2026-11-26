# Original owned-frame setup/hash and complete erase

Thirteen candidate declarations: HashInput4, Hashed3, Erase6. No acceptance credit
without exact current source, literal type, allowed-axiom and fresh combined
kernel checks including imports on Lean4.35.0-rc3. Predecessor must be accepted
and independently validated561/2876. Expected2889 checks/261 freshly rebuilt
current modules/645-source closure/384 pinned cached dependencies. All258
predecessor source files must remain unchanged.

HashInput uses29 actual source-load/capture instructions at most6 each. Original
owned frame and packet words are copied, argument.start derives the selected
owned frame count, capacity derives the requested key operand, initialized is
literal zero, and live derives the owned limit. This is an actual producer;
the runtime API does not take a future InputRep. The heap is shared rather than
copied. In particular, no equality of the original frame to a counter-updated
frame is assumed. Source-plan construction and lifetimes remain outside the
selected execution charge.

Hashed invokes existing native setup then actual hash through BankLiveFront.
Its selected bound is174+(474+allowance+allowance)+57. It preserves original
owned input and private counters; actual temporary incoming values justify
the native input representation. Readiness is derived from those operations.

Erase composes that actual returned state with Inside.run, including computed
query-miss, tail-miss and last decisions, actual context capture, protected
unlink and success tail. Core equals SAME PhysicalErase.erase and selected
head/live words equal PhysicalErase.eraseOutcome. Output ownership tracks the
conditional captured-key fuel update. Its selected charge adds actual inside
charge evaluated on the hashed state. Both destination values and arbitrary
supported key operands are theorem parameters; no desired output/cost is a
runtime premise.

One generic returned-pair adapter factors the prefix-cost addition. Its theorem
premises are discharged by the actual Inside.run correctness/charge theorem;
the executable API gains no output or cost assumption. All original twelve
targets, physical semantics, branches and selected charges are retained.

The primitive model inherits561: source/capture, native cached callback and
stack/word operations, plus one abstract Boolean selection per executed missing
branch and existing found selection. Boolean values/continuations are still
not placed in the common-word controller.85 CPU words remain unchanged; this
inventory is not simultaneous total RAM. Selected deterministic charges are
neither CPython latency nor the expected graph suffix-time theorem.

Enclosing dual-bank/controller/Core/Step/initialized History, actual graph
entry/limit binding, source/cache/control construction and all allocation and
lifetimes, simultaneous total RAM, graph expectation, full-project fresh source
verification, manuscripts/tables, reproducible CI, public pin, human referee
and Palomar submission gates remain open. No Python or runtime-table change.
