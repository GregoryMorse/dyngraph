# Installed typed ROM and finite-word program-control execution

This is progress within P04 of the existing primitive-normalization/RAM card.
The accompanying receipt determines which statements have passed. It does not
close P04, P05-P08, or either whole paper. Predecessor runtime definitions and
Python are unchanged.

`WordHashCodeMachine` executes typed opcode cells fetched by a finite `Word width`
program counter. A machine has that PC and the existing data Store plus finite
scratch bank. Its opcodes execute one expression instruction, external-register
assignment, data-RAM store, explicit jump, comparison/branch, or halt. Each opcode
contains explicit word-sized continuation addresses. Runtime execution has no
Program-tree traversal, expression list traversal, implicit return stack, or
unbounded natural-number loop counter. The runtime loop takes a finite-word fuel
counter; its natural value is only the termination measure in the proof.

The immutable typed ROM is constructed by actual successive writes into an
initially halting ROM. The installation proof establishes every installed cell's
contents and preservation outside its interval. A strict `start + cell_count <
2^width` guard prevents word-address wrap or alias. The compiler's exact length
theorem ties that guard to its produced image. No supplied output ROM or future
execution/cost trace is accepted as an input to the final invocation theorems.

`WordHashCodeCompile` lowers the already verified compiled Program control tree.
Every expression instruction gets an explicit next address; assignment, store
and skip get explicit exits. Sequence passes the second block's entry as the
first block's exit. A branch places its comparison cell before both compiled
branches, with explicit entry addresses, and both branches receive the same
enclosing exit. These construction traversals occur before invocation.

The compiler proof derives a path of actual deterministic ROM steps, including
the incoming PC at every step. All these PCs lie inside the corresponding code
interval. The path ends at the requested exit with the complete original Store
and actual returned scratch state of the compiled Program evaluator. Its length
is the computed executed-path `visits` count, bounded both by image size and by
the old selected body charge. The image constructor and this path proof discharge
the runtime loop's admission and fuel bound. `execute_correct` is about the actual
finite-word loop running on the installed compiler output, not just existence of
a related instruction sequence.

`WordHashCodeRuntime` separates `prepare` from `invoke`. Preparation constructs
and installs the typed image once and retains its ROM, stop word and fuel word.
Invocation only runs the PC/fuel interpreter; it does not call the compiler,
installer, Program recursor or expression-list constructor. Its observer follows
the actual fetched opcode and word-state transition. An expression cell adds its
previous explicit instruction-event trace to 32 abstract control/fetch units;
other cells use 32. Each cell is bounded by 64 units, and final stop costs one.
The invocation bound is therefore at most `64 * selected_body_count + 1`.

Output erasure and that executed charge are instantiated together on canonical
ABI bodies, two-word-scratch caller bodies, and every member of the actual
complete kernel inventory with the fixed shared scratch bank. These endpoints
still require the explicit compiled-image width guard; no width or ROM-placement
fact about the current initialized physical backend is claimed to follow for free.

The remaining distinctions are material:

- ROM cells are typed opcodes, not serialized arrays of ordinary data words.
  Their location tags and private-register indices need concrete word encodings,
  width checks and a proof of fetch/decode against the literal shared RAM.
- The fixed 32-unit allowances are abstract opcode/control units. They do not
  finish the literal outer primitive-instruction accounting in P05.
- Preparing/compiling/installing the image is outside invocation's charge. The
  accepted endpoints do not bound calling `prepare` anew on every inner call.
- The full finite catalog includes frontend/ingress/frame/metadata/caller/stack,
  seed/preparation and hash/shift programs, beyond the 27 bank kernels. That full
  catalog and its owned storage have not been installed in the physical backend.
- Core/Step/initialized History still uses its old bodies. The actual prepared
  ROM invocations have not been substituted there. P06 and simultaneous shared
  code/control/data/bank/caller/unlink/scratch RAM in P07 remain open.

Graph/certificate/original-label/allocator/query/raw-world coupling, prefix and
per-update expected suffix time, ordinary BFS/manuscripts, global source
registration/fresh whole-source kernel/CI, public artifact/referee/submission
also remain open. No Python latency, compiled-Lean-host cost, or whole-paper
verification follows from this component.

The component audit rebuilds current component source modules, checks literal
types and allowed transitive axioms, and runs a fresh combined kernel replay
including pinned cached dependencies. This is not a fresh whole-project source
build or an independent kernel implementation. The global registered inventory
remains a separate checkpoint.
