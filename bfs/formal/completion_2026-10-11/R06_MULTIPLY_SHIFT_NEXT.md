> Current status: steps 1–4 and automatic functional target-aware request production are now proved. [The staged producer/fixed-metadata audit](R06_automatic_producer_audit_receipt.json) includes exact actual seed bindings and concrete whole-history two-record metadata refinement. Continue with the added word-primitive costs and conditional epoch/bank-mean obligations in steps 5–7; full runtime and physical refinement remain open. Historical text below records entry states.

# Concrete hash family: checked arithmetic and remaining probability bridge

The candidate is `h_a(x) = ((a*x) mod 2^w) / 2^(w-b)`, with an odd multiplier
`a = 2*s+1` and uniform `s` in `[0,2^(w-1))`. The mathematical reference is
[Thorup, section 2.3](https://arxiv.org/pdf/1504.06804), not an axiom or a
substitute for the outstanding Lean counting proof. No claim about a collision
probability is licensed merely by citing that reference.

`WordHashOddUnits` proves odd coprimality with powers of two, modular
injectivity, absence of a zero product for a nonzero bounded operand, a
permutation of the full residue range, and preservation of arbitrary natural
cost sums under that permutation. These hold for all natural bit widths; there
is no fixed-width enumeration.

`WordHashMultiplyShift` constructs the actual bounded word multiplier and
bounded bucket value. `execute_refinement` composes the existing word-expression
multiply with a logical right shift. Its charge is five selected primitives:
two register reads and a multiply, then a word read and shift. The shift is
given an immediate bit count, as in the existing `WordHashWordResizeTarget.half`
model. It does not count deriving/storing the exponent, preparing registers,
sampling/materializing the seed, loading descriptors, or additional controller
bookkeeping. It is not yet an inserted instruction of the dictionary controller,
nor a CPython latency claim. No expectation or physical-space claim follows.

`collision_window` proves that, for ordered distinct word keys with equal
bucket values, the modular product of their difference is positive and lies
strictly below the block size or strictly above the complementary endpoint.
The window is a necessary event, not an asserted probability estimate.

## Next exact probability endpoint

For arbitrary `0 < w`, `b <= w`, and distinct `x,y : Word w`, prove

```
2^b * (sum over s in [0,2^(w-1)) of
         indicator(hash b s x = hash b s y)) <= 2 * 2^(w-1).
```

This is a uniform finite distribution and an absolute factor of two. Do not
replace it with a structure carrying universality as a field, a fixed-width
enumeration, a factor depending on word width/capacity, or a bound on an ideal
random table whose evaluation/space is not the selected word computation.

Suggested dependency order, retaining exact evidence at each stage:

1. Factor the positive key difference as `2^t*z` with `z` odd; derive `t<w`.
2. Use `odd_mod_perm`/`odd_uniform_sum` to reindex the uniform `s` by
   `(s*z) mod 2^(w-1)`. Derive the product distribution; do not assume it.
3. Prove reduction of the difference product to a fixed odd residue at scale
   `2^t`, with uniform higher bits. Count the lower and upper collision windows,
   including the case where the scale is at least the block size. Derive the
   displayed inequality from `collision_window`, handling unordered keys by
   swapping them and handling `b=0` explicitly.
4. Prove that every actually installed capacity in the initialized resize
   history is a power of two. Start at four and use the actual accepted target
   (`max 4 (2*cap)` or `cap/2`), actual preparation, retirement and the verified
   call/epoch binding. This premise is not currently supplied by the controller
   validity invariant and must not be assumed for arbitrary admitted histories.
5. Instantiate actual descriptors with the proved finite seed family, retaining
   the exact word evaluation and charging its overhead in the same actual call
   accounting. Include seed construction/sampling and stored bit-count costs;
   a bare five-operation evaluator is not the integrated hash-time theorem.
6. Derive the conditional law at each actual epoch and the finite summation
   bridge to the existing bank means. Uniform collision bounds do **not** hold
   for arbitrary seed-dependent weights. Prove the conditional independence or
   constant-coordinate weights needed by the existing weighted statements.
7. Use the now-audited paired epoch/call inputs to derive fixed reference
   candidate sets, query keys, operations and lengths. Connect graph-client
   requests and suffix parameters; shared externally supplied edit lists alone
   are not the graph client's hash-independent request-production theorem.

Keep the original R06/R07, expectation, simultaneous physical space, Python
refinement, remaining manuscript claims and final fresh whole-source/CI gates
open until their own concluding types and audit evidence are present. The
existing remote epoch audit remains unretrieved; this work neither fetches it
nor claims a result for it. No shipped implementation or performance table has
changed in this component.
