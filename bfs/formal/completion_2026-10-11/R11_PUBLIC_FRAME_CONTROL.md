# Complete finite selector, frame return and rejection

The actual selector now executes one finite program for save, normalization, decision and restore. `RAMSelectorProgram.correct_cost` proves the original full CPU state, Option-word presence and canonical payload, with selected cost at most `CPUSelector.bound+5`; its intermediate theorem also bounds the original actual charge plus 5. Finite terminal substitution preserves output registers and removes the replaced terminal charge. Execution does not decode an Option.

`RAMFrameReturnProgram.correct_cost` composes both original frame-return paths, including entered-frame preparation, ingress and callback. It proves the original full CPU state and returned logical frame, with selected cost bounded by the actual current-frame preparation charge plus 676 when entering, or 676 otherwise. `RAMRejectedProgram.correct_cost` implements actual restore, input capture and copies, proves original CPU/flag equality, and bounds selected cost by `ROMNativeCall.allowance+1680`, including its terminal.

[All 29 exact types and immutable source/report hashes](R11_frame_control_progress_997.json).

**Partial C02-B only.** The accepted handler and remaining producer/preparation/ready controls are still required for full Option(Frame) dispatch. Source construction/placement, streaming history and complete cost remain C02-C/D/E. The model retains 17 fixed output/auxiliary word registers. No Python executable or performance result changed. Final fresh whole-source/imported-kernel acceptance remains C10; both papers remain incomplete.

- C02-B producer/candidate: replace actual Option-word bind, dynamic candidate operands and Made payload with finite word operations and prove original full-state/result refinement.
- C02-B preparation: target-choice,computed tests,reservation and frame-preparation paths;preserve actual selected payload and stored stack state.
- C02-B ready/install: birth,metadata creation,frame installation and their Option payload controls;derive actual representations.
- C02-B accepted/dispatch: compile the actual protected accepted core/commit and wire both original Option(Frame) dispatch branches;rejection alone does not close dispatch.
- C02-B inventory: classify all remaining host/interpreter operations against actual executed programs;the IR census is not an exhaustive cost theorem.
- C02-C: source construction/encoding/placement,code footprint and reusable streaming input.
- C02-D: share complete-step execution and substitute all checked programs through the same resident startup/initializer/whole History.
- C02-E: conjoin same-history output with every construction,host,controller and source cost;compose C02.3 ABI work.
- C03-C10: actual graph binding,simultaneous allocated RAM,expectation,remaining LexBFS and corrected ordinary BFS,final audits/CI/artifact/referee/submission.
