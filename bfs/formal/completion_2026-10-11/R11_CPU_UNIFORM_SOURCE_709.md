# Uniform stored CPU compiler:source screen709

39 new statements in three modules passed under Lean4.35.0-rc3,commit
470d5ce1400764999581fd26d5d72b00d990b0f4. All298 literal types and allowed
axioms were checked.55 exact source/object pairs/259 statements were reused
from independently reconciled706. The fresh screen took4.75 seconds with
sampled peak cgroup memory442,761,216 bytes. Those are verifier measurements,
not graph-maintainer benchmark results. Quotas and final audit gates unchanged.

| Checked component | Concrete result |
| --- | --- |
| Actual register interface | All85 tags have concrete writers through the original state records;read-after-write and memory frames are proved;reads agree with actual OwnedCaller.read |
| Instruction compiler | Literal,move,binary arithmetic,load and store execute existing common-word primitives and refine bank plus outside-bank memory |
| Exact instruction events | Literal3;move4;binary7,or8 for expanded saturating subtraction;load/store5 |
| Structural program compiler | Sequence and selected comparison branch correctness;at most8 physical events per selected logical action |
| Actual pipeline instance | SAME OwnedCaller.copies,including initial representation from the real CPU-bank installer and a discharged safety proof |

The general theorem requires `Safe program state`. For loads/stores this
means the accessed logical address is outside the stored CPU bank. This is
an initial memory-safety condition,not a supplied cost or desired poststate.
Old typed-region and reserved-region separation are derived. The actual
copy instance discharges safety because its operations are register moves.
The remaining real controller programs' safety and translation are NOT yet
proved. Do not infer their instantiation from the general compiler theorem.

The85 words denote the stored logical CPU bank. The physical executor's11
hardware registers are also explicit and must be counted separately in the
eventual total-RAM accounting. This theorem does not prove total RAM,cold
construction,address/value generation or all enclosing code/continuations.
Remaining callbacks,loops,whole-update composition,graph runtime,ordinary
BFS/both manuscripts and final fresh-source/imported-kernel/CI/artifact/
referee/Palomar gates remain open. Original probabilistic/query/adaptive/
raw-world/prefix exclusions remain. No maintainer or manuscript change.

Exact evidence:`R11_native_charge_extension_validation_709.json` and
`R11_native_step_screen_709`. Results archive:
19f2b690349b5394788e3739fa0a8db47ff410ab6a2e6c38751de9ac1a8436fb.
Failed707/708 sources and diagnostics were archived before proof-only
repairs. Runtime definitions,theorem headers,width,budget and limits were
unchanged. No admission or additional axiom was used. This is a development
screen;accepted641/3383 and registered7370 remain unchanged.

Review704-709 records75 new source-screened statements,223 to298,in three
passing screens705/706/709. All six original full deliverables are retained.
