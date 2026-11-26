# Physical caller, ingress and four composed bank kernels

`WordHashPhysicalCaller` proves that generic CallerIR execution uses only
register operands and preserves the existing physical heap. Read-free word
expression computation and concrete word writes refine the corresponding
logical operations. Generic ingress executes actual source/destination word
moves, keeps the physical heap, and ignores its input record's heap field.
The whole ingress execution is proved invariant under replacing that unused
input heap. This is relevant because the live physical stack can differ from
logical memory inside its reserved interval.

The comparison with the reference's initial logical heap installation requires
incoming data agreement only outside the existing stack. It supplies no future
result or precomputed ready frame. A named actual 79-word initialized store
avoids elaborator expansion in that proof; the runtime still executes all
moves. No heartbeat, recursion or memory limit was increased.

`WordHashPhysicalKernels` composes actual query setup and recursive lookup;
root-frame push, unlink setup, computed word fuel, recursive unlink, root pop
and head write; overwrite; and every put branch. Put executes the actual caller
save/query/branch/restore/insert or overwrite/flag path. All four refine the
SAME corresponding logical kernels, and all four restore caller SP.

Unlink-chain admission is explicit:

    caller words.length + 4 + 4*(word width (live.val+1)).val <= stack capacity

The four extra words are the actual root frame. Bank context equality, bank
placement before the stack, and word/capacity fit remain entry conditions.
Generic ingress is not yet instantiated at the entire bank API. Actual bank
API hash/setup/refresh/return, compacting erase and migration/controller/Core/
Step/History physical composition still need proof and call admission.
Continuation storage, primitive/code-image normalization and total simultaneous
RAM space remain open; SP restoration is not that full space theorem.

The accepted receipt pins 14 caller/ingress and 13 kernel proofs, 547 rechecked
proofs, exact source bytes, allowed axioms and fresh combined kernel replay.
The 22 predecessor source modules are unchanged. Global inventory remains 7370;
whole-project source checking/CI, full runtime/space/whole-paper labels, Python,
benchmarks and manuscripts are unchanged by this component.
