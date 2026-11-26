# Core-to-initialized-History selected operation model

This component extends the immutable stack-phase, loop, unlink, mutation, bank,
compacting-erase and control/scheduling models. It changes no predecessor runtime
definition and no Python code. Its observers are proof-only and add no runtime
counters. The acceptance receipt, rather than this model description, identifies
which source, statement, axiom and combined kernel checks have passed.

Frame ingress executes `CallerIngress.charged` on the actual physical store and
adds four selected units. Lifted frame code executes the actual flat caller body
and adds eight units for composition and returned frame extraction. Syntactic
budgets use literal ingress-list lengths and `CallerIR.bound (lift code)`. There
is no assumed constant-time frame/dictionary callback or supplied output heap.

Core counts normalization, the stable put/erase or migrating scheduled operation,
counter installation and final normalization. Frame installation/return paths have
explicit selected wrapper charges: dual return 16, put return 32, erase return 16,
body dispatch/composition 16, and execute composition 16. Reference domination
uses the previous control/schedule cost bounds over the same admitted states.
Existing normalized geometry and budget lemmas discharge the next Core input.

Producer selection and candidate computation execute the same flat-store
instructions as their existing counted programs. The state lift preserves the
physical SP, saved words and cursor and uses the current physical store, including
its actual heap. Full output erasure is proved by following those literal
instruction/branch bodies. The store-only preparation inner program and lifecycle
birth inner program use the same approach. No scanning reference, supplied result,
future resource trace or cost contract is substituted for these programs. Existing
store-only observers include their executed tests, view extraction and fixed
frame ingress/lifted-body charges. Their snapshot carries no stack words, which
these inner programs do not inspect.

Every actual outer save and restore uses the finite-word physical stack-phase
observer, bounded by `512 * bound literalCode` under the existing wide-word guard.
This includes producer selection, candidate scratch saving, preparation, birth,
metadata installation, unconditional initialization and the protected 79-word
Core call. It does not reuse a logical stack's operation count for physical RAM
push/pop operations. Metadata frame budgets include both finite lane programs.

Producer selector and candidate compositions add 16 selected units, produce adds
8, and entry/start adds 16 after the counted ingress/caller bodies. Preparation
adds 16 around its stack and inner program. Birth and metadata add 16, install 16,
ready 32 and front 16. Step output counts the literal return ingress program;
commit adds 16. Rejection counts actual caller restore and 32 units. An admitted
Core path counts its protected call, commit and 32 units. These allowances are
fixed, independent of graph size, history length, raw draws and word contents.

The Step comparison uses the actual front's returned optional frame. Existing
front admission proves its geometry and stack budget from the incoming resident
limits and reserved capacity; no prospective child-cost/admission hypothesis is
introduced. The reference lower-bound lemma exposes the actual protected Core
charge on the same successful branch of the existing logical Step profile.

History counts initialization and every actual Step. Empty run costs 8 selected
units; each successor adds 16 to Step plus recursive tail. Initialized start
adds 16 to initialization plus run. Its induction follows returned frames/heaps,
uses the resident invariant's preservation theorem, and derives the next budget
from preserved caller stack length. Initialization's seed and frame-body counter
uses the actual store; initialization save/restore uses the physical phases.

The pointwise world comparison covers an initial raw word and one raw word per
edit, with a fixed edit list. The uniform finite-product bound sums the physical
counter over these raw-word worlds and applies the existing logical seeded-bank
history bound. This instantiates a selected-operation average of the actual
initialized backend. It is not an adaptive-edit law, Python latency claim, or
the complete graph/suffix expected-time theorem.
The history input consists of put/erase edits. Standalone lookup-history averages
and independence of graph-generated traces from raw worlds remain for graph coupling.

Correctness/cost endpoint statements share the original representations and
admissions. Erasure identifies the observer's complete output with actual Core,
Step, run or initialized start. Reference and ABI-work comparisons do not change
the execution. Remaining obligations include complete primitive normalization,
read-only program/operand/list ownership, outer-control placement, simultaneous
total RAM, graph/original-label/allocator/suffix and Python coupling, manuscript
coverage, fresh whole-source/global registration/CI, public pin and final review.

The component audit rebuilds its current source modules, checks literal types
and allowed transitive axioms, and replays the combined kernel including pinned
cached dependencies. It is not a fresh whole-project source rebuild or an
independent implementation of Lean's kernel. Registered inventory remains separate.
