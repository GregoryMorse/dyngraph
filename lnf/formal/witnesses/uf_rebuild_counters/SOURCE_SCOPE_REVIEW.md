# R01 turn269: actual rebuild counter suffix at native logical semantics

Exact claim: sourceUfRebuild_counterSuffixStorage derives caller DFS/graph storage
and private caller-owner preservation through actual suffix transition. The
sourceUfRebuild_counterSuffixFieldFrame derives equality of every receiver field
outside loopcounts/work/last_size/rebuilds. General proofs, no finite replay.

Domain: storage root takes ordinary BEFORE CallerGraphStorage and private caller
owner; field-frame root takes BEFORE StorageLive. Actual suffix reads looptype
and dictionary values, allocates native integer-frequency Counter dictionary,
gets SELF=3/REDUCIBLE=1/IRREDUCIBLE=2 with default0, allocates three-int list,
writes loopcounts and work=0, reads current succ dictionary key count and set
lengths for max1(size+sum), writes last_size, reads/increments/writes rebuilds.
No desired AFTER state/contents/frame/ownership/domain/SourceOuterMemory.
Counter dict references are integers; private closure through both allocations
and native role/type assignment frames derive storage and old field protection.

Native contract boundary: integer Counter frequencies/get0 are modeled by a
finite value-frequency dictionary with first-occurrence key order. This does not
prove the collections implementation or import/name resolution. Valid native
dictionary histories require consistent unique key order and typed values; full
history completeness is still open. The source AST leaf is not a proof of those
library/native realization clauses. No further CPython/allocator/ABI/GC/GIL/compiler
layer was introduced. Physical implementation/iteration/cost remain explicit;
these lemmas prove the stated abstract native trace property only.

Acceptance: first focused Lean4.35.0-rc3 build passed, 1 compiled/533 exact cache
hits. Existing if_pos deprecation warning preserved; no unchanged recheck.
Two roots/import/axiom registrations in partial snapshot_binding. Finite binding
checks entire actual original/prepared suffix AST, constants, whole sources
before/after, prior sweep leaf and exact module/root hashes. Recursive source
gate remains pending preserved256MiB failure; finite leaf cannot discharge it.
No source/checker/guard/resource change, correction application or row promotion.

Next sourceUfRebuild_normalStorage composes SAME actual chronological DFS/sweep/
suffix and derives retention of six result refs; then initializer/rebuild callers.
Other rejection paths, chronological fixed-vertex histories/current semantic-node
layout and semantic loop correctness remain. D3/R01/snapshot partial; D1/D2,
repair/caller, totality, physical/cost and both papers incomplete. Correction
prepared/unapplied; general restoration false. Goal active, prior proofs,
original/prepared sources and immutable UF witness retained.
