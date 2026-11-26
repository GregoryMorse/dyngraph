# Primitive ROM instruction step

This extends the immutable attempt-406 layout, encoding and initialization
results. Acceptance requires the new receipt, fresh source build, literal
statement/allowed-axiom audit and combined kernel replay. Candidate screens
alone are not acceptance evidence.

The program reads its program counter from a common-word RAM header. It
computes the ROM base from the protected base word and the layout's private
word offset, multiplies the stored counter by six, and loads the opcode,
target and literal-payload fields from the six-word instruction record.
The other three fields are padding and are not read. Fetch takes exactly
18 native events, including the protected-base register move.

Dispatch uses literal loads and equality branches on the fetched opcode
and target. It executes a register move, addition, bitwise conjunction or
RAM store. Reading the protected base and mask costs two register moves;
the worst dispatch takes at most 17 events. No table lookup, decoder result,
or desired operation count is supplied to the executing program.

`primitive_correct` composes these programs and proves that, given a loaded
instruction, correct base word and stored program counter, the result has
exactly the loader-plan step's RAM, x/y/z and protected metadata words.
The fetched program counter remains in the CPU's pc register. The composed
trace has at most 35 native events. Private fetch/dispatch registers may
be clobbered; this is an observation refinement, not equality of every CPU
register. `step_congr` proves that this observation relation respects a
loader-plan step.

The event unit is the existing common-word primitive machine's literal,
register move, load, store, arithmetic/bitwise operation or comparison.
Protected metadata reads are counted register moves. These are deterministic
instruction counts, not CPython latency measurements or an expected hashing
theorem. The same common-word width and constructed ROM layout are used.

Still open: initializing/advancing the RAM header and proving the complete
loop; directory representation and reads; ROM preservation across actual
loader/source calls; replacing the functional cached caller; construction
and allocation of initializer/bootstrap/controller code; simultaneous live
RAM and stack ownership; composition through the SAME complete backend,
Core/Step/initialized History; graph/suffix expected time and all final
whole-source, CI, manuscript, public-artifact, referee and submission gates.
No runtime table or shipped Python code changes follow from this component.
