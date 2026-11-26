# Exact development-cache reuse

The final fresh whole-source and imported-kernel gates are unchanged.
This optimization applies only to explicitly nonaccepting development screens.
No runtime source,theorem,toolchain or resource/acceptance limit is relaxed.

Previously every extension recompiled every module after668. Starting at705,
an unlaunched screen may reuse the complete latest independently reconciled
passing development screen. `rebase_r11_development_source_cache.py` checks
that every reused source and object is byte-identical to that screen's exact
results archive. It retains the original prepared input,driver,scope and
retrieval/observation helpers before producing the refreshed frozen input.
New or changed modules are always compiled. ALL literal statement types and
allowed axioms are checked again. Existing baseline source/object pins,
toolchain commit,cgroup quotas,timeouts and source-admission bans remain.

The remote driver checks the prior input,results and driver hashes,its passing
metadata,complete module inventory,and every reused source/object hash before
copying objects. Local reconciliation independently compares the same exact
source/object bytes in both retrieved archives. The per-screen cache review
is itself hash-pinned in the submitted specification. Recursive validation
is memoized within one checker process to avoid repeatedly decompressing the
same unchanged predecessor evidence;each unique predecessor is still checked.

For705 this changes fresh compilation from29 modules/152 statements to one
module/24 statements. The53 exact reused source/object pairs account for223
statements from701. All247 statement types/allowed axioms remain required.
This optimization earns zero final-audit or whole-paper credit by itself.
