# Verification economy review — current receipts unchanged

The plan requires targeted checks between milestones and a whole-source audit at
R19. The current native-component workflow instead rebuilds every accumulated
current module, prints every accumulated theorem's type and axioms, and replays
their combined root on each attempt. Audit 578 repeated 282 module builds and
2,975 checks to add 34 declarations; it took 2,761 seconds. Audit 577 had already
hit the unchanged 1,200-second combined-kernel timeout. This repeated work is a
specific obstacle to the user's economical completion plan.

Audit 578 retains its original complete acceptance requirements. No historical
receipt, resource limit or theorem status is changed by this review. The current
transfer candidate also retains the configured acceptance path pending a
separately implemented and validated replacement.

A future targeted receipt must identify exactly what it checks:

1. Freeze a successful baseline by source hashes, compiled-object hashes,
   toolchain identity and its completed kernel receipt.
2. Detect every changed source and its reverse import dependencies. Rebuild all
   affected modules in dependency order; reject missing or mismatched sources.
3. Check prohibited proof escapes, literal theorem types and allowed axioms for
   the affected declarations. State the actual new and retained counts separately.
4. Run a fresh kernel replay of the affected roots, including their entire
   transitive import closure. A source import outside that closure need not be
   replayed in the same intermediate component receipt.
5. Retain the baseline proof evidence for unchanged modules. Never describe
   retained checks or cached imports as newly rebuilt or newly kernel-checked.
6. Independently validate the source/object hashes, import closure, checker logs,
   quotas and exact statement scope before accepting a targeted receipt.
7. Keep the fresh whole-project source build and kernel audit at R19, reproducible
   GitHub CI, complete claim-fidelity review and submission gates mandatory.

This is an architecture proposal, not a new verification result or permission to
skip checks after a failure. It needs concrete closure/count evidence and a
separate receipt format before use. Existing acceptance scripts must continue to
reject a targeted run presented as a fresh accumulated-stack audit.

The first concrete analysis, `R11_targeted_closure_analysis_579.json`, found that
the six transfer roots import 645 local source modules, including 261 of the
288 accumulated current modules. Only 27 current modules are outside that
closure. Consequently a targeted import-inclusive fresh replay is unlikely to
remove most kernel replay time. Rebuilding and reprinting only the six changed
modules would still remove repeated build/type/axiom work. These are dependency
counts, not timing measurements or new proof evidence.

The full six backend/RAM deliverables, graph binding, both papers and every final
gate remain open. Further uncompiled helper layers do not count as progress on
those gates; the next work is compilation and composition of the prepared
transfer and batch candidates.
