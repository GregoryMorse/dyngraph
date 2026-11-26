# Actual word observation,frame read and decisions

The emitted word reader executes its concrete CPU source once,then performs an address literal,load,mask literal and bitAnd. It returns the original CPU state and a canonical wide-word embedding of the original result. The original typed reader recomputes its source when extracting its value;the new runtime avoids that recomputation.

`RAMFrameSnapshot.correct_cost` proves equality to the original frame-reader CPU state and the physical frame result, with an actual fifteen-field program bounded by 676 selected word/control operations: 15 initial writes, at most 600 source operations, 60 capture operations and one terminal transfer. `RAMDecisionProgram.correct_cost` compiles the original decision syntax, proves original-result agreement and bounds its actual selected charge by the original decision bound plus 5.

[All 37 exact types and immutable source/report hashes](R11_observation_progress_990.json).

This is partial C02-B acceptance at component source/type/allowed-axiom scope. The model explicitly adds 17 fixed word registers. Source construction/encoding, heap placement, Option/frame dispatch, other host/interpreter sites and whole resident-history substitution remain. **C02-B, C02.2 and both papers remain incomplete.** No Python executable or performance result changed. Final fresh whole-source/imported-kernel acceptance remains C10.

- C02-B: actual Option/frame dispatch,remaining interpreter and host operations;close every inventory site against the new pipeline.
- C02-C: executed or eliminated source construction/encoded placement and reusable streaming input;report fixed output-register and code footprint.
- C02-D: share the actual complete-step result and substitute all checked controllers/observations through the same resident startup/initializer/whole History.
- C02-E: complete same-history operation count,including all source/host/controller overhead;compose C02.3 ABI work.
- C03-C10: actual graph binding,simultaneous allocated RAM,expectation,remaining LexBFS and corrected ordinary BFS,final audits/CI/artifact/referee/submission.
