# Per-call source preparation and typed interpreter charge

This component extends the accepted physical-dispatch checkpoint. It does not
change that backend or the shipped Python. The receipt pins the exact checked
sources, statements, predecessor hashes and audit scope.

SourcePreparation follows the WordProgram-to-ABI, ABI-to-Program and
caller-to-Program translations. Expression compilation charges both copied
prefixes in a binary expression's two list concatenations; a load charges its
copied instruction prefix. Source Program construction traverses both branches,
including the branch that the subsequent invocation will not select. The need
observer separately traverses the source expression/code tree to compute the
scratch-bank size. Erasure theorems identify the resulting artifacts with the
ones used by CompiledDispatch, rather than assuming a translation contract.

The per-call observer uses these constructed artifacts, the constructed control
width, ImagePreparation's actual image construction/ROM-install observer, and
WideInvoke's executed-path observer. ABI, caller and word erasure theorems identify
the returned Store with actual dispatch. ABI/caller charge bounds are of the form

    source preparation overhead + 64 * selected source body work.

The word bound also includes the extra WordProgram-to-ABI translation. The
overhead includes the additional image-size scan for the external control-width
calculation and fixed outer construction actions. PreparationShape proves the
overhead independent of data-word width, using exact expression lengths, copy
charges and image shape metrics. The constant depends on the fixed source
program, not its incoming Store, selected branch, word values or data width.
This does not itself prove that all actual runtime-generated source bodies
belong to one fixed finite family.

PreparationCatalog instantiates a width-independent envelope on every member
of BankFootprint's actual complete bank word-kernel inventory, using its proved
inventory completeness. It explicitly does not include all caller/front-end ABI
bodies, frame/metadata variants or arbitrary generated source bodies. Those
require further inventory and same-pipeline cost composition.

PreparedBankFront begins that composition at actual bank setup. Its observer
uses the concrete ingress procedure followed by preparation-inclusive caller
argument-code and ABI setup-code execution. Erasure identifies its full returned
physical State with PhysicalBank.setup. The two destination cases yield one
width-independent uniform setup bound, derived from the proved ingress
instruction count and the actual caller/ABI program bounds. This covers setup,
not the following hash, query/mutation loops, controller or complete history.

Units are the declared source-construction units from ImagePreparation plus
selected typed-interpreter units from WideInvoke. A leaf expression emits a
typed instruction/list cell for 12 units; source tree constructors have fixed
4/8/16-unit actions; copied list prefixes use 4 units per cell plus 1. Depth
traversals charge node visits and max/add actions. The 32 fixed outer units cover
initial records, constant-zero scratch-function construction, control-width
arithmetic and final Store projection. Address-width calculation also charges its
full image-size traversal. Natural-number counter arithmetic is observational,
not part of the executed uninstrumented dispatch.

Scratch is currently the same constant finite-bank function used by dispatch.
Its initialization charge is closure/record construction; it is not a proof of
allocating and initializing every slot in common-word physical RAM. Similarly,
typed ROM closure writes/fetches, literal conversion and arithmetic are logical
actions here. Host Lean evaluation time, bit complexity, closure lookup cost,
common-word encoding, allocator behavior and simultaneous physical storage are
not discharged by assigning those actions source units.

The new charge is composed through bank setup, but not yet through the complete
bank/Core/Step/initialized History observers. The old Physical*Cost counters and fixed-edit uniform-product
average remain source-work reference results; their output erasure does not
turn them into the new preparation-inclusive charge. A full actual-program
envelope and domination/composition theorem are still required before transferring
that average. Graph trace independence, query/raw-world and prefix/per-update
expected suffix bounds remain separate obligations.

P04 common-word code/control and full ownership, P05 literal primitive
normalization, P07 simultaneous total RAM, P08 graph/certificate allocation,
ordinary BFS/manuscript reconciliation, registration, fresh whole-source build,
GitHub CI, public artifact and referee/submission remain open. No whole-paper,
production-Python, complete expected-runtime or physical-space claim is made.

Audit scope is a fresh build of current component modules, exact statement and
allowed-transitive-axiom checks, and fresh combined Lean kernel replay including
pinned cached dependencies, all under Lean 4.35.0-rc3. This is not a fresh
whole-project source build or an independent kernel implementation.
