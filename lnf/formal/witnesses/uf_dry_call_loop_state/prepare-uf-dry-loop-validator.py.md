import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/validate-uf-forest.py').read_text()
s=s.replace("a=f/'witnesses/uf_dry_call_forest';modules=['SourceUfDryCallForestReceiver','SourceUfDryCallForestInputs','SourceUfDryCallForestDfsFields']","a=f/'witnesses/uf_dry_call_loop_state';modules=['SourceUfDryCallLoopInputs','SourceUfDryCallLoopState']").replace('len(roots)==8','len(roots)==3').replace('UF_DRY_CALL_FOREST_SOURCE_BINDING.json','UF_DRY_CALL_LOOP_STATE_SOURCE_BINDING.json')
review='''# R01 turn233: actual UF final loop restoration

Exact claim: three universal roots derive the DFS restore private frame and retention of all captured owners, protect saved final-loop inputs through the actual forest/link suffix, and restore loop dictionaries/counts, scheduler scalars and references in literal helper order.

The private-frame root composes actual child-row restoration, interleaved DFS restoration, interval-row restoration and reverse shallow restoration. Original row owners derive from capture selections and original maintained storage; every phase retains captured owners, allowing fresh registration/DFS allocations. This is pointwise retention, not an unchanged owners-map assumption. Saved parent/type dictionaries, counts and outer tuple originate in actual capture, survive registration, paired edge addition, actual incremental DFS, selected actual dry call and prefix restoration, then survive the six DFS restore fields via the derived private frame.

The forest suffix binds the actual lp local through dryAfter tuple unpack and lp.djs_forest through the actual caller/DFS/dry/prefix/row sequence. Original forest role72 is transported from capture through those phases. The actual lp assignment, forest dictionary restore and parent/rank loop preserve saved parent/type dictionary contents and native orders, count array, outer tuple and their private ownership. Thus no saved-content oracle is supplied at forestAfter.

The final theorem derives outer locals from the saved tuple at actual dryAfter unpack. Fresh capture proves saved dictionary copies cannot be original restore targets. Original parent/type targets may alias: original payload reads prove equal native dictionary objects in that case. Existing literal loop dictionary, count/scheduler and reference roots then compose all final source assignments, clear/update operations and count slice. The result is equality with original parent/type/count heaps, original work and last_size, and all three loop references. Neither original target separation nor desired AFTER contents are assumed.

Exact BEFORE domain: maintained successor/predecessor storage, admitted loop/self roles, native lp attributes, role71 distinct from self, forest role72, original payload/item typing. Actual capture/selected registration/add/DFS/dry/unpack/prefix/row/interleave/reverse/forest/loop runs; capture selections and original child/interval native key-order coverage. Role71 is an explicit original domain; its chronological DSU constructor-to-UF-entry connection remains open. Fixed-vertex paper edge-update scope is unchanged, with registration only an internal correction dependency. No SourceOuterMemory, desired AFTER premise, physical layer or protected-content assumption is added.

Acceptance met for saved loop inputs and final loop observations through the actual caller prefix and restore sequence. Whole helper/caller, R01, D3 and snapshot_binding remain partial. Next sourceUfDryCall_restoreLoop_dfsForestFields preserves the six restored DFS observations and forest/lp/original item parent/rank through the final loop suffix using existing loop frames and actual forest results. Complete helper composition, fallback/rebuild, cleanup/rejection branches, chronological role and Jungle/graph/read/self/operand/semantic-node layout, D1/D2, repair/caller, totality, physical/cost/aliases and both papers remain open. Original audited UF witness and prior proofs retained; correction prepared/unapplied.

Lean4.35.0-rc3 passed both changed targets once: one compiled module each, with 333 and 334 exact cache hits. Exact checked sources, logs and generators are retained with SHA256. Versioned binding inherits every original/prepared source hash and literal dry-call/full restore-helper guard. Hash binding does not turn finite replay into a universal proof. Controller full audit remains outside the model turn after trusted immutable capture. No whole claim status or Goal completion advanced.
'''
start=s.index("review='''");end=s.index("\n(a/'SOURCE_SCOPE_REVIEW.md')",start)
s=s[:start]+'review='+repr(review)+s[end:]
start=s.index("for name in ['make-uf-forest-entry.py'");end=s.index(':\n raw=',start)
s=s[:start]+"for name in ['make-uf-dry-loop-inputs.py','make-uf-dry-loop-state.py','prepare-uf-dry-loop-register.py','lnf-uf-dry-loop-register.py','lnf-uf-dry-loop-register.log','prepare-uf-dry-loop-validator.py','validate-uf-dry-loop.py']"+s[end:]
s=s.replace("len(r['focused_builds'])==3","len(r['focused_builds'])==2")
s=s.replace('Validated eight actual UF forest roots','Validated three actual UF loop roots')
Path('/tmp/validate-uf-dry-loop.py').write_text(s)
