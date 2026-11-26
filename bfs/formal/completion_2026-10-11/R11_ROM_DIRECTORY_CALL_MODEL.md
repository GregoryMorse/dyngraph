# Physical directory and RAM-selected loader calls

This component extends the immutable attempt-426 complete native loader.
Acceptance requires fresh exact-source/type/axiom checks and combined kernel
replay. Candidate screens alone do not accept proofs.

The existing reservation contains the word counter followed by 98 directory
words: two words for each of the actual 49 forms. Address bounds, separation
from the counter and instruction corpus, and no-wrap properties are derived
from the constructed layout. Directory positions and instruction lengths
fit the common word. The invariant specifies every physical directory word,
not just the currently selected entry.

A fixed emitter stores the actual catalogue positions and lengths in RAM.
Its 98 writes take exactly 490 native events. Combined with computed metadata
and the instruction-corpus initializer, the literal initialization count is
`6*d+8+30*nativeCode.length+490`. Both initialized RAM structures and correct
base/mask metadata are proved from the constructor. Old typed source RAM is
preserved. Building and allocating the initialization program itself remains
outside this literal emission count.

The reader uses the word row ID, protected base and literal offsets. It
multiplies the row ID by two, performs address arithmetic, and loads the
actual PC and fuel words from RAM, in ten native events. Saving the PC to
the private header adds four. Loading an entry's fixed row-ID literal adds
one, for fifteen events total. The ID identifies one of the finite 49 entry
programs; its construction/control refinement is separate from executing
that literal. No functional directory traversal occurs in the reader.

The composed invocation executes that entry sequence and then the actual
RAM-instruction loop. PC and fuel are derived from the physical directory,
rather than supplied as call-entry premises. For a constructed directory,
loaded corpus and computed base, its result matches reference-plan execution
with the separately proved final private counter. The returned count is at
most `46*code(entry).length+17`, including directory reads, fuel loading and
counter storage. Initialization produces these RAM premises for every entry.

The instruction corpus, all 98 directory words and both protected metadata
words survive a complete invocation, so subsequent loader calls reuse them.
These deterministic word-RAM primitive counts are not CPython latency or an
expected hashing theorem.

Still open: execute the subsequent source interpreter and prove whole-call
ROM/directory lifetime; substitute native cached invocations into the actual
backend; account for initialization/bootstrap/controller program construction
and allocation; place direct controls and the continuation stack; compose
SAME complete Core/Step/initialized History; prove simultaneous total RAM and
graph/suffix expected time; and finish whole-source, CI, manuscript,
public-artifact, referee and submission gates. Python and runtime tables are
unchanged. No full R06/R11/paper gate closes here.
