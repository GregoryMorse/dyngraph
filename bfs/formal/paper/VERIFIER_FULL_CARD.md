# Finish the recorded verifier

Target: the literal `LEX:prop:verify` acceptance, promised linear time under
the explicit dictionary model, and its order/fringe/slice recoveries; necessary
dependency of `LEX:complexity:probability`. Entry is `verifiercache_04` (558
unchanged modules). No new major obligation or host-runtime requirement.

The selected program is `PaperVerifierRecordedWord.check`: actual canonical
recording, charged candidate conversion, simultaneous tree comparison, and the
complete identity/expected-map/leaf/rest/null/residue validator in one shared
dictionary. Source equality targets `PaperRecordedVerifier.check`, not a
neighboring cheap program. Canonical output field bounds follow by preserving
`Fits` through `History.run` and transporting along the recorder's checked
`History.Equiv`. No second heap proof or assumed output field invariant.

`InputFits` states only bounded input fields, including malformed candidates.
Let `Q` be graph volume plus candidate tree/domain/cache volume. The standard
word format uses `bits >= 10`, `width >= 2*bits+4` and `64*Q < 2^bits`.
Derive the dictionary room `131072*Q < 2^(width-2)` arithmetically from these
input-format margins; do not assume total work. The target complete operation
bounds are `2^24*Q` words and `2^17*Q` requests; the SAME retained-seed expected
word bound is `2^36*Q`. Derive `Q <= (2*K+6)*(n+m+1)` from the paper's fixed
linear candidate-size promise. All loops terminate structurally or through
the already proved initialized recorder. A concrete one-bucket empty state
instantiates dictionary initialization; the outer constant control charge
covers constant setup, not a free variable-sized table clear. The single
retained uniform seed is the explicit mathematical randomness source.

Reconcile the actual acceptance with the canonical history and complete cache
validity, then reuse checked order recovery, specified-time fringe and slice
projection. A claim closure must enumerate these and the word-input model;
do not promote the dynamic update-time, global model-space or whole-paper
claims. All earlier proof bytes and failed inputs remain recoverable.

Acceptance: Lean 4.35.0-rc3, exact statement/allowed-axiom/fresh imported-kernel
checks, unchanged driver, guarded local controls, one authorized .111 job with
8 GB/no swap, every Lean file <= 10,000 lines, first/final source-only freezes
and middle deltas. Maximum six submissions of this approach before a real
strategy review. Cleanup failed objects only after verified recovery; no push
or CI dispatch. Fresh acceptance passed in `evidence/verifierfull_04`: 565 modules / 3,045 declarations, including all 21 new declarations.

The remaining output remark has since passed in `evidence/partitionoutput_02`.
The exact [clause reconciliation](evidence/partitionoutput_02/claim_reconciliation.json)
closes `LEX:prop:verify` under the explicit word/dictionary model. Proceed to
the existing dynamic, global word/space, component, ordinary BFS and S08 exits.
