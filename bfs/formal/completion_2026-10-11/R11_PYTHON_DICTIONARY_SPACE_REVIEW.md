# Retained dictionary capacity: representation audit

The live-record RAM bound and CPython allocated memory require separate scope.
No Lean space gate is closed by this audit, and no runtime code was changed.

`R11_python_child_dictionary_capacity_01.json` checks the real `BFSTree`
interface. There are k centers, one permanent anchor per center, and k mobile
leaves. Moving all mobile leaves through the centers leaves 3k tree edges on
3k+1 vertices. Each old center keeps only its anchor. The dictionaries retain
capacity from their earlier children. The final tree has the same parents and
ordered children as a freshly constructed tree. At k=512 the center dictionaries
occupy 9,478,144 bytes versus 132,976 bytes in that fresh tree, about 71.3 times.
These are dictionary object sizes, not payload sizes or process RSS.

`R11_lexbfs_dictionary_capacity_01.json` separately checks the same pattern
through actual `_apply_addition` and `_apply_removal` calls, up to k=32. Each
mobile leaf gets the next-center edge before its old-center edge is removed.
The graph stays at 3k or 3k+1 arcs. Independent distances and the replay oracle
are checked after every completed phase. At k=32, after 1,984 real updates on
97 vertices and 96 final arcs, the center dictionaries occupy 37,376 bytes,
versus 8,112 bytes for the same live children freshly represented. The larger
k=512 interface experiment is not claimed to be a tested updater history.
Neither finite experiment is a universal asymptotic theorem.

The manuscript's size lemma counts certificate nodes, leaf payloads and maps.
The complexity theorem is conditional on its representation assumptions and
states a certificate-space bound. Neither theorem establishes a CPython RSS
bound over arbitrary histories. A short representation qualification and a
sentence beside the finite-run RSS results make this distinction explicit.
The current finite benchmark values remain valid measurements. No timing
results need regeneration for a prose-only clarification.

Do not add an occasional whole-dictionary rebuild and keep claiming per-update
expected constant-time removal without a new analysis. Such a repair can add
linear work to an update whose charged suffix is small. A future implementation
change must preserve the required update model and trigger the user's complete
timing regeneration requirement. The native backend still owes actual
construction, allocation/deallocation, ownership lifetimes and simultaneous
total RAM, including dictionary/control/compiled-code storage. The existing
CPU-register count is not that theorem. All original full R11 and publication
targets remain open.
