# Actual primitive and metadata translations:source711

16 new statements in two modules passed. All314 literal types and allowed
axioms checked under Lean4.35.0-rc3,commit470d5ce1400764999581fd26d5d72b00d990b0f4.
58 exact source/object pairs/298 statements reused from709. Fresh screen time
3.70 seconds,sampled peak cgroup memory436,367,360 bytes. These are verifier
measurements,not maintainer benchmark results. Limits unchanged.

The translations cover ALL constructors of the EXISTING Primitive.Atom,
Primitive.Program and MetadataMachine.Program. Their logical state effects
are proved equal to the results of the existing execute functions,lifted
through the actual caller's state records. Their selected-action charges are
bounded by those same executions' actual event counts,including expanded
saturating subtraction. Composition with the checked physical compiler gives
at most8 times those native event counts,with full bank/outside-memory
representation,under the explicit translated-program address-safety condition.

The actual MetadataMachine.captures instance has a discharged safety proof
and exactly8 physical primitive events,with initial representation supplied
by the actual CPU-bank installer. The installer construction cost is separate.

General actual-program load/store safety is NOT yet discharged. Backend
right/left shifts are separate existing operations,outside Primitive.Atom;
they are not covered merely by this translation. Native callbacks,controller
loops,finite enclosing code/continuations,cold ownership,allocation/lifetimes,
total RAM,graph expected time,ordinary BFS/both manuscripts and final fresh
source/kernel/CI/artifact/referee/Palomar gates remain. Original exclusions
remain. No whole-update,expected graph-time or whole-paper claim is added.

Exact evidence:R11_native_charge_extension_validation_711.json and
R11_native_step_screen_711. Results archive:
f1db92d0bd76bda1484697b17628a831cd4ade6dd2ebe9f12515eb888f98287b.
Failed710 source was archived before explicit sequence-unfolding/state
alignment repairs. Runtime definitions,theorem headers and all targets stayed
unchanged. Accepted641/3383 and registered7370 unchanged. No maintainer,
manuscript or performance change;no new benchmark campaign is required.
