# Callback staging: completed in source screen713

The original proposed targets below are now proved by the actual emitted
procedures:28 restore events and27 commit events. Screen713 checked39 new
statements; screen715 checked the actual staged callback composition. See
R11_CPU_STAGED_CALLBACK_SOURCE_715.md for exact scope and evidence and
R11_NEXT_CALLBACK_CONTINUATION_716.md for the next obligation. The original
task is preserved below as the entry specification.

Entry:source711 passed16 new/314 cumulative statements in60 modules. The
actual primitive and metadata execute families now have checked translations.
General memory safety remains explicit;all full-paper gates stay open.

Implement real physical metadata staging BEFORE declaring native callbacks
composed. Use existing MetadataMachine.Program and its executed events. Its
physical13 registers(ordinary11 plus base/mask) suffice;no extra register or
assumed snapshot is needed. The following counts are PROPOSED targets,not
proved results. Derive them from emitted instructions.

Restore from the85-word bank,target28 events:

1. Restore base and mask first. For each:literal.x its stored CPU address,
   load.y from.x,then captureBase.y or captureMask.y:three events each.
2. Restore ordinary registers in the explicit order
   `[pc,tag,a,b,c,d,next,y,z,fuel,x]`. For each register r:literal.x its
   stored CPU address,then load.r from.x. Restore x LAST:two events each.
3. Prove memory unchanged and every one of the13 returned metadata words
   equals the corresponding original stored-bank word. Instantiate with the
   actual full Rep.bank and CPUPrimitive.metadataRegister/ordinary mapping.
   No desired output contents may be supplied as a contract.

Commit returned ordinary registers,target27 events:

1. captureMask.x saves the returned ordinary x in the physical mask word.
   The original logical mask is already retained in its separate bank cell.
2. For `[pc,tag,a,b,c,d,next,y,z,fuel]`,emit literal.x the bank address for r,
   then store.x from.r. Prove these operations preserve all source registers
   other than x,so their values come from the ACTUAL returned CPU state.
3. readMask.y recovers the returned x;literal.x the bank cell for logical x,
   then store.x from.y. The original y was committed before its reuse.
4. Restore the physical mask from its unchanged bank cell with literal.x,
   load.y,captureMask.y. This adds three events and supports the subsequent
   physical Cache invariant. Prove the actual final mask equals that bank
   word;only claim equality to the input mask when derived from bank/Cache.
5. Prove all11 ordinary bank values equal the actual input CPU values and
   every nonordinary bank cell and old/reserved region remains unchanged.
   A proof-side fill observer may describe the memory effect,but actual
   writes must come from the emitted physical instructions. Prove rather
   than assume source-register preservation throughout the store loop.

Suggested split:CPU metadata restore and CPU metadata commit modules. A
generic fill-values congruence lemma can connect the physical store loop to
CPUStorage.fill;the implementation itself must read actual CPU registers.
Use CPUStorage.address_injective,not numeric evaluation of huge addresses.
Every target fits by the existing CPU-bank layout proof. Keep the current
width,budget and completed source files unchanged.

Following composition:restore,ACTUAL ROMNativeCall.invoke,commit. Derive
typed-memory/Cache facts from actual prestate and bank representation,then
use existing invoke correctness/frame/allowance theorems. The proposed
staging overhead is55 events plus the actual native call. Do not supply a
desired native-call cost or future representation as a structure field.
Do not assume full raw-memory trajectory equality when the representations
only agree outside the CPU bank;state the observation/refinement precisely.

Primitive.Atom does not contain shifts. Actual BackendShift.step and
BackendLeftShift.step explicitly implement the standard unit-cost word-RAM
shifts;retain that unit and do not replace them by width-dependent loops.
Their target-language support and backend/controller translation remain.
So do actual safety instantiation,finite controller code/continuations,cold
source/code ownership,allocation/lifetimes,total RAM,all-call fits,graph
expected time,BFS/manuscript and final audit/CI/submission obligations.

Workflow:write reviewed new sources and inventory actual theorem counts;
REVIEW predecessor711. Guarded prepare712,then prelaunch
rebase_r11_development_source_cache.py712711(reuse60 exact source/object
pairs/314 statements),compile new modules and recheck ALL types/allowed
axioms. Launch on111 under existing8GB/no-swap/3600s/source300s quotas,note,
observe the same unit,retrieve terminal BFS evidence under standing
authorization. Archive failures BEFORE repairs. Checkpoint a pass once,
update exact scope/ledger,guarded verify_plan.py,and BFS-only commit. Review
710-715 when terminal;keep the full goal active. No LNF/79/watcher/STOP,
resource/kernel-limit increase or push is authorized by this task.
