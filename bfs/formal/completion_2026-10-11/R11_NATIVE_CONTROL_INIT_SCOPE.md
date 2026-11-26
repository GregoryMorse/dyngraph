# Native four-counter initialization

This component requires its matching passed receipt and full validator. Drafts
and screening alone grant no accepted proof credit.

The target adds16 declarations in two modules to accepted518/2630, with231
fresh current modules,615 source closure,384 pinned cached dependencies and
combined fresh kernel replay including imports on Lean4.35.0-rc3. Every229
predecessor source must remain byte-identical. This is a component audit, not
a fresh source audit of the entire project.

The state extends the existing51-register bank/depth CPU by four common-word
counter registers. The55 registers are enumerated and read explicitly. A
capture copies one existing extra CPU register to one counter, charges one
word move, and proves its effect on every enumerated CPU register. It neither
allocates memory nor assumes a correct counter value.

The initializer executes the existing native source load for current-frame
head/count/otherHead/otherCount, then captures the loaded value. Each slot is
charged at most six selected word operations; the whole initializer at most24.
The output represents the actual WordHashPhysicalCore.control constructor on
the represented current-frame view. Inputs may have arbitrary counters and
arbitrary depth, and need no initial incoming-register representation. The
backend physical relation/cache, incoming words, depth and payload address
are preserved. The initializer obtains data by actual source instructions;
its implementation is not supplied a future-correct frame or counter tuple.

The capture unit is the same one-word CPU move used by the existing incoming
and depth adapters. Existing source-load units are those of the accepted
native backend. The counted primitives exclude allocation and Python latency.
The current-frame view still needs binding to the enclosing frame-loader
pipeline. This component does not implement counter mutation during bank
operations, fixed-operation producers, erase/controller/Core/Step/initialized
History, code/cache/control construction, allocation/lifetimes, simultaneous
total RAM, graph expected time or any final manuscript/CI/submission gate.
An explicit finite CPU inventory is not a simultaneous whole-program RAM bound.
