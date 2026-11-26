# Actual native dictionary cost chain:source screen701

| Endpoint | Actual run and scope |
| --- | --- |
| Core | `OwnedCore.run`,including entry normalization and all migrating/nonmigrating put/erase bodies,bounded by the same physical execute profile |
| Marshalled/protected call | Actual argument capture,save/Core/restore and finish/commit bounded by original semantic Core work on its actual staged stack |
| Step | SAME `OwnedNativeStep.run` output observation and cost,including actual frontend and accepted/rejected dispatch |
| History | SAME `OwnedNativeHistory.run` private continuations,frame-read/loop cost,and original edit/raw list |
| Initializer | SAME `OwnedInitializedHistory.run`,fed by the actual initializer's returned frame/state;no assumed future Sound prestate |
| Original-law mean | SAME initialized run's selected operation charge under the original fixed-edit finite raw-product law |

The exact mean bound is the unnormalized finite sum over(2^width)^(k+1)
worlds,at most that number times
`overhead + factor * (62 + 3290994*k)`. Both factor and overhead are closed
constants. It uses existing initial representation/Cache,layout,stack-space,
limit and word-space premises. No expected dictionary-cost premise is added.

Evidence:223 literal statements in53 candidate modules;28 freshly compiled
modules/128 statements and25 exact source/object pairs/95 statements reused
from668. All223 types/allowed axioms checked. Exact sources,driver,toolchain,
input/results archives and live resource evidence independently reconciled
in `R11_native_charge_extension_validation_701.json`. This is a development
screen,not fresh whole-source/imported-kernel acceptance. Accepted641/3383
and registered7370 unchanged.

Remaining:actual finite data/control/source/code/catalogue ownership and
fits,cold construction,executed encoded accesses,allocation/deallocation and
enclosing lifetimes,total simultaneously live RAM,all-call fit,graph/query/
adaptive/prefix instantiation,ordinary BFS/manuscript fidelity,full fresh
source/kernel evidence,CI,public artifact,referee and Palomar artifacts.
All original exclusions remain. No full-R11 or whole-paper gate is closed.
