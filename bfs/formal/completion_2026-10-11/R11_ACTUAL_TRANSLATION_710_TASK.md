# Next actual translation component:710

Completed by source711;see [checked scope](R11_CPU_ACTUAL_PROGRAMS_SOURCE_711.md).
Continue with [physical metadata staging712](R11_PHYSICAL_METADATA_STAGING_712_TASK.md).
The instructions below describe the completed component's original exits.

Entry evidence:source709,298 statements/58 modules;39 new compiler statements
checked. All704-709 attempts reviewed;75 new statements across that card.
Full target and all six original deliverables remain. Goal active.

Build a combined actual-primitive and actual-metadata translation component.
Use the already checked uniform compiler;do not create a parallel cost model.

1. Add a concrete projection/lift between the actual OwnedCaller state and
   its existing MetadataMachine state,plus the six-layer mapping from the
   actual metadata/ordinary register tags into the85-register bank. Prove
   read and memory agreement and the lift-composition law.
2. Translate ALL existing `WordHashCommonPrimitive.Atom` constructors into
   uniform CPU instructions. Prove their logical state result equals the
   actual `Primitive.atom` result lifted through the real state records.
   Include actual load/store effects;no supplied future-state equality.
3. Translate actual `Primitive.Program` skip/atom/sequence/branch structure.
   Prove exact state effects against its existing `execute` and bound the
   translated selected-action count by that execution's actual event count.
   Account for the original two-event saturating subtraction.
4. Translate actual `MetadataMachine.Program` core/readBase/readMask/
   captureBase/captureMask/sequence. Prove exact state effects and event
   charge transfer against the EXISTING metadata execute function.
5. Compose these translations with CPUProgram.correct_cost. State remaining
   memory safety explicitly;do not call it discharged for arbitrary actual
   programs. Instantiate actual `MetadataMachine.captures` and prove its
   safety directly. This supplies a real additional family instance.
6. Pin exact source/types/allowed axioms and source/object reuse. Update the
   ledger with which actual families are translated and which safety facts
   are discharged. Do not promote generic Safe assumptions to whole-pipeline
   verification.

Suggested implementation:one module for projections and actual primitive
translation,one for actual metadata translation and composed instances.
Inventory theorem names/counts AFTER writing sources,then write REVIEW.json
with predecessor709. Keep previous runtime definitions and checked sources
immutable;new source components require their own explicit scope review.

Lean4.35 notes from707-709:keep the large width/layout/budget constants
locally irreducible while elaborating word-indexed instruction datatypes;
do not raise recursion limits. Reduce scalar charge definitions before
`decide`,and use explicit `Nat.le_trans`. All failures are archived.

Prelaunch:guarded prepare_r11_native_charge_extension.py710<folder>,then
guarded rebase_r11_development_source_cache.py710709 BEFORE launch. Reuse58
exact source/object pairs/298 statements;compile new or changed modules and
recheck ALL literal types/allowed axioms. Launch on111 with existing8GB/no
swap/3600s/source300s limits. Note the attempt,observe the same unit,retrieve
terminal BFS results under standing authorization,archive failures BEFORE
repairs,and checkpoint a pass once. Review710-715 without pausing the goal.

Following obligations:actual backend callbacks and all controller loops,
finite enclosing code/continuations and fits,no-wrap,cold construction and
source/code ownership,allocation/deallocation/enclosing lifetimes,total RAM
(including physical hardware registers),SAME Core/Step/initialized History
and original fixed-edit raw-law mean,graph expected time,ordinary BFS/both
manuscripts,and final full fresh-source/imported-kernel/CI/artifact/referee/
Palomar gates. Preserve all original query/adaptive/raw-world/prefix
exclusions. No LNF retrieval/resumption,watcher,STOP change,79 work,quota/
kernel-timeout increase or push is authorized by this task.
