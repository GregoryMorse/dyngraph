# Actual count and tree-comparison clients

Necessary dependency of `LEX:prop:verify` and
`LEX:complexity:probability`, within the existing S02.interfaces/S04.expectation
exits. The programs use the accepted standard word-RAM/shared-dictionary
model. No Python, compiler, ABI, packaging or host-allocation claim is made.

`PaperVerifierWordTable` executes actual tagged single-word reads/writes.
Its point-lookup, frame and count-representation laws follow from the checked
word-key encoding and actual dictionary actions. Its `Counts` relation covers
the keys a client can query; it supplies no constant-time scan or total cost.

`PaperVerifierWordReset.reset` visits its entire key list, including duplicates,
and writes actual zero entries. It has exactly `64*(length+1)` scalar words and
`length` requests. `both` executes the two supplied lists separately, with no
runtime concatenation: it derives zero counts on their union from arbitrary
old records, at `64*(|C|+|D|+3)` words and `|C|+|D|` requests. No global zero
map, fresh namespace or unit-cost table clear is a premise.

`PaperVerifierWordBuild` derives the source count and mass bounds from the
input list, then executes the count-building reads/writes. Its exact cost is
`192*|C|+64` words and `2*|C|` requests. `PaperVerifierWordConsume` executes
the actual zero test and count decrement. It returns the exact source result,
including rejection branches, with at most `192*|D|+64` words and `2*|D|`
requests. It caches the read reply for decrement, while the conservative
source meter counted an additional logical read. Saturating subtraction is a
fixed comparison/decrement in the word model. Bounds on every newly formed
count and mass follow from the source construction or preserved word range.

`PaperVerifierWordBag.check` composes those SAME resets, build and consume
procedures. It decides exact permutation, including multiplicities, from an
arbitrary old scratch store. For `N=|C|+|D|+1`, its complete bounds are
`512*N` scalar words and `4*N` requests. Its retained-seed finite-sum bound is
`2097152*N*samples(width)`. Explicit domains bound input keys, the tag/owner,
the counted length and the record/request room. The post-reset and post-build
representations are derived, not caller-supplied correct-next-state contracts.

`PaperVerifierWordCompare.compare` performs the simultaneous tree traversal,
using that multiset checker at cells and the existing charged request-free
ordered comparison for annotations. `Fits` states the ordinary numeric word
domain of labels/times/payloads; it does not require a valid candidate tree.
For total input weight `W`, its exact source result decides history equivalence,
with at most `2048*W` scalar words and `8*W` requests. Its retained-seed sum is
at most `4194304*W*samples(width)` under the exposed word/room margins.

This comparison branch is not yet composed with the accepted word recorder.
Candidate identity and complete leaf/rest/null/residue validation remain open,
including scratch-namespace frames and derived canonical-output field bounds.
The existing request-free conversion/recovery/projection programs should be
reused. Full verifier expectation, dynamic higher clients, global finite
domains/simultaneous space and other paper exits retain their existing ledger
requirements. This component alone closes no whole-paper claim.

The accepted source/type/axiom/fresh imported-kernel evidence is
`evidence/verifierjoin_01` under Lean 4.35.0-rc3. The original eighteen
client statements and all algorithm definitions survived the failed approach
unchanged. Fourteen public mathematical source equations provide the explicit
recursive-state/result transport used by the successful proof. The required
six-attempt review and its original failed-input hashes are retained in
`VERIFIER_WORD_SIX_ATTEMPT_REVIEW.json`; no old failure is relabeled a pass.
