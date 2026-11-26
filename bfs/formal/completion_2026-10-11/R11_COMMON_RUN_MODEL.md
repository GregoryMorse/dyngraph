# Persistent encoded execution and compiled-call refinement

This checkpoint extends `R11_common_word_audit_receipt.json`. Its predecessor
proved common-word single-step simulation and a six-write cell installer.
The full common-word/RAM card and both paper goals remain open.

## Definitions and proof chain

`WordHashCommonImage.install` recursively invokes that actual installer for
every compiled cell. It preserves the input heap/register/scratch/PC relation,
preserves earlier code cells, and establishes `ImageLoaded` for the entire list.

`WordHashCommonPersistence.step_effect` derives the actual interpreter's
memory writes from its fetched numeric encoding. `effect` is used on the proof
side; the executable `WordHashCommonCode.step` remains the same as in the prior
checkpoint and does not invoke the typed ROM or evaluator. Write separation
proves the interpreter preserves every installed code cell. It also preserves
control cells 1–3; only control cell 0 is the instruction's PC output.

`WordHashCommonRun.ProgramLoaded` connects the encoded image with the existing
typed ROM on the active prefix. The prefix length may be smaller than the
layout's code capacity. This is deliberate: the interface can accommodate a
future shared layout for a finite family of programs without requiring each
program to choose a different physical word width. Constructing that common
family and its ownership envelope is still an obligation.

`WordHashCommonRun.run` reads PC, stop, and fuel from common-word control cells
0, 1, and 2. Each iteration invokes the existing encoded interpreter and writes
the decremented common-word fuel back to cell 2. Termination follows from that
actual stored fuel. `run_path` simulates a typed execution path, maintains the
state and persistent code relation through every step, and reaches the same
final state with sufficient fuel. Code preservation is proved by the procedure;
it is not an assumed field of the state relation.

`WordHashCommonInvoke.ready` compiles the source, installs the entire encoded
image, and writes entry PC, stop, and fuel into control cells. `invoke` runs that
memory. `invoke_correct` instantiates the path and fuel obligations using the
existing compiler theorem. Its hypotheses are the input state relation, code
capacity, and the finite typed-control address fit. `ABI_correct` constructs
those size/fit obligations for the actual ABI compilation and proves that
native output heap and caller registers equal the existing prepared ABI
dispatcher's output. It covers arbitrary admissible data width and source;
there is no narrow-word semantic fallback.

`WordHashCommonFrontends.project` is a theorem-side abstraction of encoded heap
and caller registers. It is not called by native invocation. Its generic ABI,
caller, and word-program bridges identify native execution with the actual
`WordHashSourcePreparation` outputs used by the preparation-inclusive backend.
Default instances construct the code/address/scratch bounds for each source;
generic instances permit reuse of a larger common layout. This connects all
three compiled frontend forms semantically, without proving that the enclosing
backend's direct control/stack operations have already been translated.

## What is not established

These are semantic refinement results. They do not count a literal common-word
primitive set, charge source/image construction and allocation, or prove a
simultaneous memory bound. The new interpreter is connected to a complete
compiled invocation, but replacing every call within the SAME Core/Step/
initialized History is still required. The existing fixed-edit finite-product
mean remains about selected source/typed units until that cost refinement is
proved. No graph-generated/adaptive/query/raw-world/prefix expected suffix
runtime theorem follows from this checkpoint.

The incoming `Rep` is an explicit state relation, rather than a cost or height
contract. A global physical initializer/ownership construction must instantiate
it for the whole backend and bound all simultaneously live data, source, code,
controller, register, scratch, and preparation storage. Per-invocation interval
sizes do not discharge this obligation.

The proof sources, literal theorem statements, transitive allowed axioms and
fresh combined kernel replay are pinned by the receipt. Current component
sources are freshly compiled; the 384 project dependencies remain hash-pinned
cached dependencies. This is not a fresh whole-project source rebuild or an
independent kernel implementation. The registered inventory remains 7370.

Python, manuscripts, and runtime tables are unchanged. Whole-paper, final CI,
public artifact, referee, and submission gates remain open.
