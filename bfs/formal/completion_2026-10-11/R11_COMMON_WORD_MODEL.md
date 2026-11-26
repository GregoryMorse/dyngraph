# Common-word refinement checkpoint: scope

This development follows the preparation-inclusive initialized-History checkpoint
(`R11_prepared_history_audit_receipt.json`). It does not replace that checkpoint
or prove either whole paper. The active common-word/RAM card remains open.

## Concrete definitions

`WordHashCommonWord` embeds data and control into a single finite word type.
Common-word addition and multiplication wrap at the common width; a low-bit
mask recovers the original data-width arithmetic. Saturating subtraction is
implemented by a comparison, zero, and subtraction. The preservation lemmas
compare these actual operations with the previously verified typed operations.

`WordHashCommonLayout` constructs disjoint heap-address, code, register,
scratch, and control intervals. All locations fit a constructed common width;
this is a theorem, rather than a representation assumption. The 79 caller
locations have explicit indices and a proved round trip. The code interval
contains six words per instruction. For an ABI source, its private interval has
`6 * sourceShape.size + scratchNeed + 84` words, independent of data width.
This is an interval-size fact, **not** a simultaneous-allocation theorem.
The heap interval is an address domain borrowed from the typed heap. Its full
cardinality is not asserted to be allocated. The constructed common width is
`2 * dataWidth + 7 * sourceShape.size + scratchNeed + 108`; a uniform family
bound and connection to the manuscript's machine model remain required.

`WordHashCommonRAM.Rep` relates actual shared-memory heap, register, scratch,
and PC cells to the typed state. Its fields are pointwise cell equalities;
there is no assumed step simulation or cost bound. Region separation proves
the four kinds of writes preserve the corresponding state relation.

`WordHashCommonCode.step` reads the PC and six encoded fields from that SAME
memory. It dispatches numeric tags and performs common-word address arithmetic,
reads, masked arithmetic, comparisons, and writes. It does not invoke the typed
ROM, an expression evaluator, or a semantic decoder. Its scratch operands are
encoded absolute addresses; masks are encoded instruction fields.

`WordHashCommonStep` proves a single native step simulates every typed opcode,
including both branch comparisons. `WordHashCommonInstall` installs an
instruction with six actual shared-memory writes, proves the encoded fields
are loaded, preserves the input state relation, and composes installation with
the single-step simulation. Thus the local loaded-code hypothesis is discharged
for this concrete single-instruction installation. This does not yet establish
a persistent installed program through multiple steps.

## Obligations retained

- Serialize a whole code image, establish its loaded-code invariant, and prove
  data/control execution preserves every installed instruction.
- Simulate a multi-step run, including actual stop/fuel/controller continuations,
  and compose the SAME prepared Core/Step/initialized History execution.
- Count a specified literal common-word primitive set along the executed
  procedure, including installation, source preparation, and allocation work.
- Construct a uniform finite source/code family and account for simultaneously
  live source, code, controller, scratch, registers, and dynamically owned data.
- Transfer the fixed-edit finite-product typed mean only after the above cost
  refinement. It currently concerns selected source/typed units, not physical
  time. Graph-generated/adaptive/query traces, raw-world and prefix expected
  suffix bounds remain outside the checkpoint.
- Complete ordinary BFS and LexBFS manuscript claims, registration, whole-source
  verification, GitHub CI, pinned public artifact, and referee/submission gates.

No Python implementation, manuscript, or runtime table changes in this checkpoint.
The original 112-claim inventory and 20-round gates remain in force.

## Audit interpretation

The receipt identifies the exact accepted attempt, sources, literal theorem
types, allowed transitive axioms, and fresh combined Lean kernel replay. The
audit freshly compiles the current component modules and uses the same 384
pinned cached project dependencies. It is not a fresh whole-project source
build or an independent implementation of Lean's kernel. Failed attempts are
preserved with their exact sources and diagnostics. Elaborator failures were
addressed by explicit normalization and an arithmetically equal reordered width
formula; resource and heartbeat limits were not raised.
