# Complete native ROM-loader composition

This component extends the immutable attempt-418 counter, loop-cost and
49-form prefix-safety results. Acceptance requires a fresh exact-source,
literal-type, allowed-axiom and combined-kernel audit. Candidate screens
alone do not accept proofs.

`Match` relates all RAM addresses except the private counter header, plus
x/y/z and protected base/mask words. It respects every reference loader
instruction and complete reference-plan execution. Proved store-prefix
safety transfers across this relation. Once the final header value is
known, the relation gives exact equality of the full observable state
with the counter-written reference result.

The loop theorem is about the actual word-fuel-controlled ROM interpreter
introduced at attempt 418. Its induction derives the next encoded segment,
word counter, fuel value, metadata and store safety after each actual cycle.
It does not assume that later ROM fetches succeed or supply an execution
cost contract. The result equals reference-plan execution on every RAM
address except the private header. That header is proved to contain
`word(startPC + plan.length)`. Private CPU registers may differ.

The returned primitive count is bounded by `46*plan.length+2`, with the
previously proved literal/compare guards, encoded fetch/dispatch, counter
stores and fuel decrement. The reference plan supplies the specification;
the executing loop reads instructions from RAM, not from that plan list.

Frame lemmas prove that a reference store below old `past` preserves every
extra-region address. These combine with actual-cycle refinement to preserve
an arbitrary loaded ROM image after each valid native cycle and after a
complete valid loop. Extra RAM outside the counter is preserved as well.

The catalogue offsets are computed by a width-independent finite lookup.
Each actual loader form is proved to occupy a contiguous slice of the
same flattened corpus installed by the real initializer. Slice bounds and
loaded fields are derived from that corpus, rather than assumed separately.
The family theorem instantiates store-prefix safety for every actual entry,
proves the native loader's reference result and operation bound, and proves
preservation of the entire instruction corpus across each completed call.

Call-entry premises remain explicit: correct computed base metadata, the
chosen entry's PC in the RAM header, its instruction count in the word-fuel
register, and the initialized corpus in RAM. Corpus initialization and
metadata provenance are already proved. Physical directory construction and
reads, and loading the initial fuel, are not included in this literal loop
bound. The mathematical offset lookup is not claimed as a charged runtime
directory reader.

Still open: physical directory/fuel initialization and selection; substituting
these calls for the functional cached caller; ROM preservation through the
subsequent source interpreter and enclosing backend; initializer/bootstrap/
controller construction and allocation; direct control and stack ownership;
SAME complete Core/Step/initialized History; simultaneous total RAM; graph/
suffix expected time; and whole-source, CI, manuscript, public-artifact,
referee and submission gates. The shipped Python and performance tables
are unchanged. No full R06/R11/paper gate closes here.
