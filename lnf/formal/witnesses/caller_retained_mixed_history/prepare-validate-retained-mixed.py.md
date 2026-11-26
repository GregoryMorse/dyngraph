import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('/tmp/validate-rejected-outer.py').read_text()
p=p.replace("witnesses/caller_rejected_outer_d3'","witnesses/caller_retained_mixed_history'")
p=p.replace("(f/'CALLER_REJECTED_OUTER_D3_SOURCE_BINDING.json').read_text()", "(f/'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json').read_text()",1)
p=p.replace("(f/'CALLER_REJECTED_SNAPSHOT_HISTORY_SOURCE_BINDING.json').read_text()", "(f/'CALLER_REJECTED_OUTER_D3_SOURCE_BINDING.json').read_text()")
p=p.replace("modules=['SourceCallerRejectedOuterReads','SourceCallerRejectedOuterJungle','SourceCallerRejectedD3Fields']", "modules=['SourceSnapshotHierarchyValues','SourceCallerRetainedMixedHistory']").replace('len(roots)==6','len(roots)==5')
start=p.index('review=');end=p.index("(a/'SOURCE_SCOPE_REVIEW.md')",start)
review='''# R01 turn216: general mixed caller snapshot, graph and hierarchy

Exact claim and acceptance: actual chronological mixed rejected insertion and accepted retained non-tree deletion histories preserve the original six-field snapshot contents, derive current semantic graph reads and exact changing edge-list membership, preserve current graph domain/caller memory and the tree attribute object, and reconstruct current hierarchy from native rows. Ordinary initial hierarchy memory supplies semantic child/parent contents; no per-step AFTER reads or SourceOuterMemory is assumed. Initial represented trees are general, not limited to the registered-star constructor.

SourceSnapshotHierarchyValues extracts child contents by actual dictionary reference/array functionality, and parent contents by actual attribute/dictionary functionality. It rebuilds hierarchy at current row and parent addresses using native snapshot reads plus existing registry ownership. SourceRetainedMixedCalls is an inductive trace of actual source calls, parameterized only by semantic parent function, labels, caller and root; it takes no desired output states. Its rejected constructor requires the pair absent in current edges and endpoints root-or-current-incidence. Its deletion constructor requires the actual non-tree parent guard and root-or-current-surviving-incidence. Edges remain unchanged after rejection and are filtered by pair after deletion.

The accepted deletion theorem composes the existing full caller field theorem, native semantic incidence, actual current graph-domain result and dfsSnapshotReads_treeClockFrames. The mixed induction threads current memory, native graph, snapshot and tree-object frame. Every deletion reconstructs its hierarchy at actual current addresses, so earlier rejection rollback may reallocate rows. sourceRetainedMixedCalls_fromHierarchy derives the payload invariant from ordinary BEFORE hierarchy memory and returns a current hierarchy witness with fresh row/parent addresses, alongside exact native snapshot and graph results.

Whole statement/domain review: D3 requires non-tree deletion and non-adopting insertion to preserve Jungle/all timestamps. This batch closes the native mixed-history snapshot/graph/hierarchy dependency for fixed semantic vertices, root label1, retained endpoints and actual normal outcomes. No Configuration validity premise or AFTER correctness certificate is hidden in the trace. Abstract parent/children and all snapshot fields/orders survive, while native graph row enumeration and child row addresses may change. This is a general kernel induction, not finite replay. It does not yet reconstruct all17 mixed-history current reads or prove arbitrary accepted/adopting histories. The earlier constructed/rejected-history all17 and D3 bridges remain preserved.

Next finite dependency: sourceRedSeqStateRegistration_mixedCalls_currentOuterReads binds actual constructor/registration/paired seed to this history, uses preserved native payload shapes to reconstruct all17 final reads, then reviews whole R01. Whole R01/D3/snapshot_binding remain partial. Seeded-graph Configuration validity, D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, prepared/unapplied UF correction and both papers remain open; Goal active.

Verification: exact Lean4.35.0-rc3 commit470d5ce1400764999581fd26d5d72b00d990b0f4. Hierarchy helper required explicit unfolding of equivalent child encodings and compiled in the first composed build. Mixed induction required renaming a reserved identifier and using Prod equality projections explicitly. Failed logs retained. Final focused build reused the sealed hierarchy module. Five roots/imports and versioned frozen-source binding registered for trusted immutable capture/controller audit; no manual full audit, guard or resource change.
'''
p=p[:start]+'review='+repr(review)+'\n'+p[end:]
p=p.replace("('/tmp/lnf-rejected-outer-register.log','REGISTRATION.log.md')", "('/tmp/lnf-retained-mixed-register.log','REGISTRATION.log.md'),('/tmp/lnf-snapshot-hierarchy-1.log','FAILED_CHILD_ENCODING.log.md'),('/tmp/lnf-retained-mixed-history-1.log','HIERARCHY_PASS_MIXED_RESERVED_NAME.log.md'),('/tmp/lnf-retained-mixed-history-2.log','FAILED_PAIR_EQUALITY.log.md')")
a=p.index("for n in [");b=p.index(']:',a)
p=p[:a]+"for n in ['make-snapshot-hierarchy.py','make-retained-mixed-history.py','add-retained-mixed-entry.py','fix-retained-mixed-history.py','prepare-retained-mixed-register.py','lnf-retained-mixed-register.py','prepare-validate-retained-mixed.py','validate-retained-mixed.py']"+p[b+1:]
p=p.replace("len(results['focused_builds'])==2", "len(results['focused_builds'])==1")
p=p.replace('Six roots, current17 and guarded D3 after rejected histories','Five roots, general mixed-call snapshot/graph/hierarchy')
Path('/tmp/validate-retained-mixed.py').write_text(p)
p=Path('/tmp/lnf-retained-mixed-register.py');s=p.read_text().replace("['lnf-retained-mixed-history-2.log']", "['lnf-retained-mixed-history-3.log']");p.write_text(s)
