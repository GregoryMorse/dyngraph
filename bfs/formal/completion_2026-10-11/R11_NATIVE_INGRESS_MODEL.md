# Finite incoming-word transfer and bank-front candidates

These candidates have zero proof credit until their complete source and
fresh combined kernel audit passes.

`Ingress.State` contains the existing 21 common-word CPU registers and 29
explicit incoming common-word registers: 15 frame words, 10 packet words
and four argument words. An enumerated register type and completeness/count
lemmas expose all 50 words. The incoming bank contains no duplicate heap;
the physical ingress preserves the existing shared RAM.

The executable transfer uses only the incoming common-word register bank.
Each instruction moves one selected incoming word into scratch, then
executes the existing native register-write sequence. Its proposed bound
is six operations, including register-address construction and RAM write.
The fixed 79-instruction transfer therefore costs at most 474 operations.
The state-only transfer is related to its separately counted profile and
to the same `PhysicalCaller.ingress`.

`InputRep` is an explicit representation condition on these 29 registers.
It is not a cost or reference-answer contract. The transfer theorem alone
does not prove that the enclosing caller constructed this incoming bank.
Constructing the words from the actual controller/frame/packet fields,
charging those copies and allocations, and proving their lifetimes are
still required before whole-bank/History or simultaneous-RAM closure.

`BankFront` follows transfer with the actual RAM-selected argument/ports-load
and setup/refresh callbacks. Its targets are the same `PhysicalBank.setup`
and `PhysicalBank.refresh`. Its proposed charge is 474 plus two callback
allowances. Its hashed front additionally composes the concrete three-stage
native hash, adding the proposed 57-operation envelope and targeting the
same `PhysicalBank.hashed`. Both the already represented incoming registers and the ROM
cache remain explicit prerequisites; neither initialization is free.

The 50-register transfer wrapper and 22-register unlink wrapper have not
yet been joined with a proved shared lifetime/allocation policy. No sum or
maximum of their inventories is promoted to a whole-program RAM theorem.
Full bank, erase, controller, Core/Step/initialized History, graph expected
time, whole-source/CI/manuscript/artifact/referee/submission gates remain open.
