import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import ast
reg=ast.parse(Path('/tmp/lnf-uf-whole-restore-register.py').read_text())
values={node.targets[0].id:ast.literal_eval(node.value) for node in reg.body if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name) and node.targets[0].id in ['closed','domain','residual']}
review='''# R01 turn235: complete normal UF helper observations

Exact claim: '''+values['closed']+'''

Domain: '''+values['domain']+'''

The reference theorem derives the current outer tuple through actual capture/registration/candidate-add/incremental-DFS/selected-dry-call frames. The existing native prefix theorem reads this tuple and proves all three self DFS assignments. A suffix frame starts from the actual prefix read, derives native attribute typing and transports it through child rows, pred/root/optional-level interleave, interval rows, reverse restore, forest/lp/link restoration and final loop restoration. Each field exclusion is instantiated by the literal DFS reference name.

The complete helper relation reads the outer 17-tuple and inner 6-tuple, selects native locals and sequences existing actual source operation relations. It does not supply a desired AFTER certificate or constrain local references to original targets by assumption. The whole-helper theorem derives local identities from the actual saved contents, proves snapshotTupleValues injective, and derives original tree.succ from the literal capture. Actual caller registration/add/DFS tree-attribute frames, the dry-call named-field frame, prefix named-field frame and child row-slice attribute frame bind the child dictionary receiver. The read occurs after the child-row slice loop, at its source evaluation point. It then constructs the existing child block run and composes the passed actual DFS/forest/link/loop observation roots. Original dictionary/count aliases use their existing rollback proofs. Original native orders and every original child/interval row remain in the conclusion.

Acceptance met: complete normal helper observations under the explicitly stated domain, with actual unpacks and receiver binding. No whole D3, snapshot_binding, R01, rejection claim or paper status is promoted. This result is not execution totality. Captured row selections and key coverage are still explicit premises. UfSavedRow.values is an unused ghost annotation in the actual items/subscript/slice relation; an arbitrary annotation cannot be inferred correct. The next proof must relabel those annotations without changing actual keys, row/source addresses or runs, then select values from protected captured payload and discharge the native selection clauses. This is an honest remaining domain gap, not an AFTER premise hidden in the model.

Residual and exact next proof: '''+values['residual']+'''

Two changed modules passed exact Lean4.35.0-rc3, one compiled module each, 337/338 exact cache hits. Initial checks exposed a reserved identifier and insufficiently explicit local types; those were fixed. Exact checked sources, generators, failed and passing logs are retained with SHA256. The versioned binding inherits original/prepared source hashes and every prior literal helper/dry-call/checker guard. No checker/resource changes, no manual full audit, no unchanged Lean recheck. Trusted Stop capture/controller audit remain external; Goal active/incomplete.
'''
s=Path('/tmp/validate-uf-dry-loop-fields.py').read_text().replace("a=f/'witnesses/uf_dry_call_loop_fields';modules=['SourceUfTreeReceiver','SourceUfDryCallLoopFields']","a=f/'witnesses/uf_whole_restore';modules=['SourceUfDryCallRestoreReferences','SourceUfInsertionRestoreRun']").replace('len(roots)==6','len(roots)==2').replace('UF_DRY_CALL_LOOP_FIELDS_SOURCE_BINDING.json','UF_WHOLE_RESTORE_SOURCE_BINDING.json')
a=s.index('review=');z=s.index("\n(a/'SOURCE_SCOPE_REVIEW.md')",a);s=s[:a]+'review='+repr(review)+s[z:]
a=s.index('for name in [');z=s.index(':\n raw=',a)
s=s[:a]+"for name in ['make-uf-dry-references.py','make-uf-whole-restore.py','prepare-uf-whole-restore-register.py','lnf-uf-whole-restore-register.py','lnf-uf-whole-restore-register.log','prepare-uf-whole-restore-validator.py','validate-uf-whole-restore.py','lnf-uf-dry-references-1.log','lnf-uf-whole-restore-1.log']"+s[z:]
s=s.replace('Validated six actual UF final DFS/forest roots','Validated two actual UF whole-helper observation roots')
Path('/tmp/validate-uf-whole-restore.py').write_text(s)
