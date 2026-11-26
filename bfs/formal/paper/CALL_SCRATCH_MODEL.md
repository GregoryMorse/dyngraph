# D3 next-call scratch composition

This is a necessary dependency of the existing all-case/history deliverables
in `INITIALIZED_EXPECTATION_TARGET.md`. Claim anchors are `LEX:thm:correct`,
`LEX:thm:complexity` and `LEX:extra:mixed_sequences`; obligations remain
S03.maintenance and S04.expectation. It creates no new major obligation.

`CALL_SCRATCH_TARGETS.json` froze the exact complete cached-update theorem
before these supporting proof modules were written. The target preserves
every hypothesis, correctness clause, returned-state clause, growth bound
and expected-cost bound of `PaperCacheJoinMean.correct_mean`, adding the
empty memo required by the next call. Its algorithm is the original
`PaperCacheJoinMean.execute`. The new modules contain proofs only; they
introduce no algorithm, dictionary implementation or key encoding.

The proof chain consumes the actual paid reconstruction/reset result.
Partition drain preserves its memo region. Destructive collection and
boundary collapse preserve it while deleting certificate records. The
split branch's fork and cell-map edits, and the actual row seeding, preserve
it as well. Existing continuation frames then carry it through the computed
search; cleanup, boundary fill and cache normalization supply the final
next-call state. No future memo invariant or table family is supplied.

The dictionary extensionality lemma is used only to connect two already
proved record descriptions of the same returned dictionary. It derives
equal lookups from that dictionary's row invariant, rather than assuming
the output descriptions equal or rerunning an alternative algorithm.

Expected work retains the accepted standard-model statement and its
unconditioned finite-uniform mean over one retained seed. Input numeric
domains are explicit OLD margins. D4 must still derive global finite
domains and simultaneous mathematical storage. The input assumptions
contain no traversal budget, termination result, next invariant or total
expected-cost bound. Python, interpreter, ABI, compiler, host packaging and
concrete runtime allocation remain outside the completion boundary.

Submission 4 passed the full source/type/allowed-axiom/fresh imported-kernel
audit on Lean 4.35.0-rc3: 645 modules / 3,265 statements, including 18 new
proof statements. [Acceptance receipt](CALL_SCRATCH_ACCEPTED.json) and
[current progress](CALL_SCRATCH_PROGRESS.json) pin its exact sources.
The exact first source/statement freeze and the original pre-helper target
are retained. At most six submissions use this approach; a seventh requires
a substantive source-bound review. Acceptance requires the unchanged
Lean 4.35.0-rc3 source/type/allowed-axiom/fresh imported-kernel checks.

This closes the next-call scratch dependency, not D3 or
the whole paper. Raw API registration/inert/active dispatch, initialized
history expectations, D4, corrected components, ordinary BFS and final S08
remain the existing required exits.
