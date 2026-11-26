# Checked original initialized CPU descent

Attempt **805** checks 20 named statements in four modules under Lean
`leanprover/lean4:v4.35.0-rc3`. The cumulative public-source component baseline is
**701 named statements / 131 named modules / 886 dependency modules**. Exact
source, named types, allowed axioms and cache lineage were independently
reconciled. Final whole-source/imported-kernel acceptance and the full-paper
goal remain open.

The initializer implements the original **literal `.x := 0`, then capture `.x`
as depth**. It establishes actual stored typed zero from an arbitrary incoming
depth word, preserving full bank representation, `CoreRep`, `Cache` and the
outer frame. It executes seven measured CPU primitives. Neither original
initializer operation was optimized away.

The loop composes the checked unlink round with an increment on continuing
transitions, in the original descent order. Its reference is exactly
`WordHashUnlinkMachine.descend`, with source `visits` including the terminal
advance. Halting transitions carry their load/clear effects into the returned
reference state. Typed depth and the limit/counters/incoming/owned frame travel
through the actual execution.

Termination follows from strict decrease of actual stored RAM fuel: the round
decreases it when continuing, and the increment preserves it. The generic loop
proof is instantiated with those actual procedures and checked source
equations. No desired decrease, result or cost contract is assumed. The
state-only runtime is proved to erase the separately measured loop.

With `A = WordHashCommonROMNativeCall.allowance`, the checked bounds are:

| Procedure | Measured CPU primitive bound |
| --- | --- |
| Original initializer | exactly 7 |
| One descent step | 2A + 2748 |
| Complete descent | (2A + 2748) · source visits |
| Initializer plus descent | (2A + 2748) · source visits + 7 |

After initialization and descent, **actual stored RAM depth + 1 equals source
visits**. The zero initializer discharges the depth-typing premise and the
source no-overflow condition follows from the bounded source fuel word. This
connects the real control word to the source visit count.

These are prepared CPU-target execution counts. Host Lean evaluation,
source/AST construction, allocation/lifetimes and enclosing stored
controller/code ownership are outside the literal counts. This component does
not prove the graph-level expected-time theorem or simultaneous space bound.

Attempts 797–804 are preserved as failed historical inputs. Repairs changed
proof bodies only: runtime definitions, all 20 statement headers, exact targets
and limits remain frozen from 797. The final check reports no errors and the
allowed-axiom audit excludes synthetic admissions from failed experiments.

Original resume/unwind, prefix/suffix and full `PhysicalBank.unlink` remain
next. Both original clear call sites must be composed at their original
locations. Enclosing Core/Step/initialized history, initial physical
representation, finite stored controller/code ownership, simultaneous RAM,
graph expectation, ordinary BFS, both manuscripts and final
source/kernel/CI/public-artifact/referee/submission gates remain open. No Python
implementation, manuscript or runtime table changed.

See [the itemized record](R11_descent_progress_805.json) and
[the independent validation](R11_public_component_805/validation.json).
