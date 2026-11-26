# Generated loader, control initialization and stored interpreter

The exact-source audit receipt determines acceptance. This component builds
on the accepted generated-field/image development without modifying its
125 predecessor modules.

The candidate is first screened against the hash-pinned accepted attempt
388 imports. This preflight is diagnostic only. Acceptance subsequently
rebuilds every current module freshly, checks literal types and allowed
axioms, and performs the fresh combined kernel replay including imports.
The preflight output directory is separate and is not in the acceptance
build's import path. All resource limits are unchanged.

`WordHashCommonGeneratedCall.control` uses the actual generated emitter for
the control-cell address and the supplied narrow control value. The code
address formula with a static offset is proved equal to `controlAddress`;
it does not supply the large base address as a literal. Each actual store
equals the original RAM write and preserves both computed metadata words.
Each emits at most seven events; the three control stores emit at most 21.

`ready` executes generated image installation followed by those control
stores on its actual resulting state. Its memory is exactly the existing
`CommonInvoke.ready` memory. Its bound is `42*code_size+21` events, and both
metadata words are preserved. This replaces the literal-based loader and
literal-based control initialization in this invocation, not throughout
the enclosing backend/history development.

`warm` passes that actual installed core machine to the existing primitive
stored-word interpreter. Its output store equals the typed compiled program
result; `warm_rep` establishes the full typed RAM representation, including
the resulting scratch state and PC. Both protected cache words survive.
The combined actual trace bound is
`42*code_size+87*selected_source_work+29`. No correctness procedure is
substituted for the executed interpreter and no different initial memory
is used to obtain the cost theorem.

`cold` first executes the existing computed power/mask initializer and then
executes `warm` on that resulting state. It therefore discharges the two
cache-value hypotheses and gives the bound
`6*dataWidth+42*code_size+87*selected_source_work+37`. Cold initialization
is O(dataWidth); it is not constant-cost work per update.

`family_warm_correct_cost` instantiates the existing shared layout, source
compilation and fits/scratch results for all 49 actual source forms. Its
constructed allowance `42*codeCapacity+87*familyWork+29` is independent of
data width, machine state and selected family entry, under initialized
cache hypotheses. It is a bound on generated installation/control/run
events, not on the construction of its program inputs.

## Width-independent source templates

`WordHashCommonSourceTemplate` retains raw Nat literals in a program syntax
with no width parameter. Its expression compiler, ABI compiler and caller
compiler construct that syntax without taking the machine width. Generic
structural proofs show that specializing it to any width yields exactly the
existing expression and compiled-body/caller programs. `family_specializes`
instantiates this relation for all 49 real entries; `family_size` transfers
the existing source size to each specialized program. This is exact equality
of compiler output, rather than a separate correctness claim for a different
procedure.

These raw program templates have not yet been lowered to the encoded `Value`
field descriptors consumed by the generated RAM installer. In particular,
raw control offsets and scratch fits must be related to the actual wide
compiler, and raw literals must reach the existing executed masking path.
The specialization theorem does not count evaluating the compiler or
allocating its outputs.

## Remaining obligations

The compiled program, its typed cells and descriptors, and the constructed
loader program are still supplied inputs. Their construction and allocation
are not executed or charged by this counter. Raw program specialization to
the real compiler is proved; encoded-field image construction and its
executed generation/allocation charge are not.
The old literal-loader branch is retained unchanged as historical evidence.

Cache preservation for this invocation is proved; global initialization,
persistent cache ownership/lifetimes and catalogue/controller placement
are not. Direct enclosing backend control/stack and the SAME complete
Core/Step/initialized History must use the generated invocation before a
whole-backend claim follows. Simultaneous total RAM and allocator behavior
remain open. The typed/source finite-product mean is not promoted to a
physical whole-update expected-time result. Graph, query, adaptive/raw-word,
prefix and manuscript/full-source/CI/artifact/referee gates remain open.

The units are the previous mathematical common-word primitive events plus
two explicit metadata registers and their move events. They are not Python
latencies or Lean evaluator timings. Production Python, performance tables,
and the embedded data-width random-word law are unchanged. Neither R06 nor
R11 nor the full-paper verification gate is closed by this checkpoint.
