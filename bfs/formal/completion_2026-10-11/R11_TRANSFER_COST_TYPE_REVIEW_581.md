# Transfer gate review after attempts 579–581

The original complete-paper objective and all six full backend/RAM deliverables
remain unchanged. No full deliverable or transfer acceptance gate closed. The
accepted entry is still578 / 2,975 checks; the inventory remains separately7,370.
This is the required architecture review after three focused transfer attempts,
not an allowance extension, a goal pause or a proof-completion claim.

## Evidence

-579 failed one reference-frame rewrite. It was archived before repair.
-580 passed all26 candidate compiles, all288 accumulated fresh module builds,
literal theorem types and allowed-axiom checks, then exceeded the unchanged
1,200-second fresh combined kernel replay limit. It was archived with zero
new proof credit.
- Two nonaccepting profiler jobs used unchanged580 sources and the same pinned
toolchain,8GB aggregate/no swap/3,600-second cgroups and300-second per-module
compiler caps. Both completed and were retrieved with source/object hashes.
Their results cannot be used as whole-component acceptance.
- The named profiler identified five slow compiler-kernel declaration checks:

| Declaration | Seconds |
| --- | ---: |
| `OwnedLoadSetup.finish_correct_cost` |23.754 |
| `OwnedLoadSetup.run_correct_cost` |26.965 |
| `OwnedTransferLoad.tail_correct_cost` |23.881 |
| `OwnedTransferLoad.body_correct_cost` |26.941 |
| `OwnedTransferLoad.run_correct_cost` |27.440 |

The other four new modules compiled in approximately half a second each.
These are compiler-profile timings, not individual timings from the separate
fresh replay that timed out.

## Rejected first repair and next test

Changing six closed bound aliases from `def` to `abbrev` did not improve the
initial compile:581 reached TransferLoad at about52.8 seconds, essentially the
same as580. The retry was deliberately interrupted before repeating the full
audit; its runtime programs and bound values were unchanged. Saved failure
evidence records `KeyboardInterrupt`, not a theorem counterexample. No new
proof credit is awarded.

Alias-to-expanded-bound conversion is still a hypothesis about the five slow
checks, not an established cause. The next bounded attack restores the original
definition hints and uses proved equalities plus a generic cost-bound transport
lemma. The generic lemma must abstract the result before it is instantiated,
avoiding reconstruction of concrete program-result conjunctions. Each equality
must be proved from the actual bound definition; no desired cost, future state,
ownership assumption or missing-branch success may enter the runtime procedure.

Run the existing candidate preflight before spending another full audit. If the
five checks remain slow, inspect state/reference conversions instead of making
another alias-only variation. No old accepted source may change silently, no
check may be skipped and no memory/time cap may be raised to clear this gate.
The original card range remains578–589; launched attempts and interrupted
attempt evidence remain in its history.

## Subsequent bounded tests

582 restored the definition hints and introduced explicit bound equalities and
generic inequality/specification transport. All30 candidate declarations passed
the nonaccepting compile screen in51.337 seconds, measured between the first
screen log and first accumulated-build log. The job was deliberately interrupted
during the accumulated build; its retrieved evidence is archived with zero
acceptance credit. This improves the initial screen but establishes neither a
cause for the fresh replay timeout nor a passing whole-component kernel check.

583 additionally parameterizes the closed bound formulas by the actual native
call allowance. The same30 candidate declarations passed the nonaccepting
screen in79.741 seconds. This is slower than582, so parameterization is not a
demonstrated performance repair. The accumulated full audit is still pending.
Public correctness/cost statements, runtime procedures, bound values, original
full targets and resource/checking limits remain unchanged. Do not repeat an
alias-only variation without new diagnostics if this replay fails.

Full controller/Core/Step/initialized History, real graph bindings,
construction/allocation/lifetimes, simultaneous TOTAL RAM, expected runtime and
all manuscript/source/CI/public artifact/referee/Palomar gates remain open.
