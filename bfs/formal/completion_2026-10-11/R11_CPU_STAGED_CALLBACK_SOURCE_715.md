# Actual staged callback: source screens713 and715

The emitted metadata restore executes28 primitive events and restores all13
physical metadata words from the existing85-word logical CPU bank. Its memory
is unchanged. The emitted commit executes27 events, stores all11 returned
ordinary words, preserves other bank cells and old/reserved memory, and
restores the mask from its bank cell. These39 statements passed screen713.

Screen715 adds10 statements composing those actual procedures with the actual
ROMNativeCall.invoke. Initial bank/outside-memory representation and existing
typed-state/Cache predicates discharge native-call readiness. The actual
returned memory represents the canonical lift of the actual called metadata
state, its abstract store equals the existing Source.reference result, and
its charge is at most NativeCall.allowance+55. No future cost or poststate
contract supplies those conclusions. The actual restored physical memory is
the native call input; raw-memory trajectory identity with another input is
not claimed.

Evidence: CURRENT_NATIVE_CHARGE_EXTENSION_713.json and
CURRENT_NATIVE_CHARGE_EXTENSION_715.json, their independent validations,
retrieved exact sources, terminal units, compiled objects, literal types and
allowed-axiom reports. Screen715 compiles2 modules/10 statements and reuses62
exact source/object pairs/353 statements; all363 types and allowed axioms are
rechecked under Lean4.35.0-rc3. This is a development screen, not a fresh
whole-source or imported-kernel acceptance. Accepted641/3383 is unchanged.

The immutable710-715 ledger records65 new statements and zero closed full
deliverables. Post-call typed/Cache continuation, repeated/interleaved calls,
actual backend shifts/controllers, general address safety, finite code and
ownership, total simultaneous RAM, graph expected time, ordinary BFS and
final fresh-source/kernel/CI/public-artifact/referee/Palomar gates remain.
No Python, manuscript or benchmark source changed in this card.
