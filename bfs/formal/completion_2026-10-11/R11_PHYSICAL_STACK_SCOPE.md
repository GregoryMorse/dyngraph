# Shared-RAM stack component

`WordHashPhysicalStack.State` contains one `Store.heap`, a finite-word absolute
stack pointer, the saved-word scratch registers and cursor. Its execution
functions never keep a stack list. The logical list appears only in the
representation relation and proofs. Live words occupy the reserved interval
`[base, base+capacity)` and the physical heap agrees with the logical heap
outside that interval.

The proof establishes nonwrapping addresses, physical push/pop and pure
register/cursor/fuel operations, and stack-only instruction-list refinement.
`caller_save_refines` and `caller_restore_refines` instantiate the actual
79-location register inventory. `initial_rep` starts an empty stack on arbitrary
old RAM without a prepared stack buffer. `caller_roundtrip` proves restored
registers and SP and outside-region heap agreement after running the actual
save and restore programs. Two equality theorems cover the duplicated programs
in StepCost.

Capacity and nonwrap are explicit entry conditions, not a proved full-update
space bound. The `wordCode` case is explicitly excluded by `stackOnly`; this
module does not assume its footprint or claim it preserves stack RAM. The next
obligation is to prove the actual word programs' memory footprints and connect
them to bank ownership and stack placement, then compose physical execution
through the existing pipeline with admitted capacity and owned fuel bounds.
Physical instruction-cost normalization and simultaneous peak remain open.

The accepted receipt identifies exact sources, theorem types, allowed axioms,
and fresh combined kernel replay. The existing 17-module logical Step/History
pipeline is rechecked unchanged beside this component. Importing both into the
audit root does not prove whole-pipeline physical composition. This component
adds 19 proofs to 447 previous checks; the registered inventory stays 7370.
Python, performance tables, manuscripts and full-paper labels are unchanged.
