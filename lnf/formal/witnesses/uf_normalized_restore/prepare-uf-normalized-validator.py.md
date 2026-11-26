import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
import ast
reg=ast.parse(Path('/tmp/lnf-uf-normalized-register.py').read_text())
values={node.targets[0].id:ast.literal_eval(node.value) for node in reg.body if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name) and node.targets[0].id in ['closed','domain','residual']}
review='''# R01 turn236: normal UF restoration without caller row-selection premises

Exact claim: '''+values['closed']+'''

Exact domain: '''+values['domain']+'''

The generic row proof changes only UfSavedRow.values, which no actual native row operation reads. The map preserves key/row/source and all intermediate heaps/owners, the dictionary iteration order, every subscript read and every slice write. The actual row loop derives old-row and saved-source references against its entry dictionaries: array slices preserve dictionaries, so induction transports the native reads back to entry. Captured SnapshotDictionaryLists supplies a payload value for every actual saved-source reference; normalization chooses that value and proves the captured selection clauses. No arbitrary preexisting ghost annotation is asserted correct.

The whole-helper root derives actual tuple locals and the child receiver exactly as the previous literal helper proof, then normalizes the actual child slices using prefix frames and captured contents. The derived child selection supplies original child-row ownership, retained through actual capture/registration/edge/DFS/dry/prefix. The existing native entry-frame theorem derives private saved-memory protection through the child block. The actual pred/root/optional-level interleave private frame then protects both saved old-interval and saved source-interval dictionaries. This precedes interval normalization and avoids assuming interval selections while proving their own saved inputs. No AFTER frame or protected-state certificate is supplied by the caller.

Child and interval key coverage follow from original DfsSnapshotReads completeness and native dictionary consistency already expressed by the two original reads of the same dictionary: injectivity identifies their stored key orders, and absent-key equivalence identifies payload and reference domains. Forest coverage remains explicitly conditional; it has not been inferred from an arbitrary dictionary order.

The normalized child and interval lists rebuild a complete helper run with precisely the same native states. The passed whole-helper root then proves the original self DFS references; original loop dictionaries/counts/scheduler/reference fields; pred/root/enabled-level contents, child/interval/reverse dictionaries and every original mutable child/interval row; original forest dictionary/lp and all original forest item parent/rank fields. All original alias cases remain handled by existing rollback proofs. Normal finite source execution remains a domain restriction, not a totality claim.

Acceptance met: the previously explicit child/interval selection and child/interval key-coverage premises are eliminated from the complete actual normal-helper observation root. R01, D3, snapshot_binding, rejection/caller correctness and both papers remain incomplete. No whole-row ledger status changes.

Residual and exact next proof: '''+values['residual']+'''

Two changed modules passed exact Lean4.35.0-rc3, one module each with exact cache reuse. Exact checked sources, generators, failed/passing logs and SHA256 are retained. Initial checks exposed missing local type/reduction hints and a consumed local equality; fixed before the passing checks. The versioned binding inherits all original/prepared source hashes and literal helper/dry-call/checker guards. Original witness/proofs preserved; correction prepared/unapplied. No checker/resource change, manual full audit, unchanged Lean recheck or native Goal lifecycle change. Trusted Stop capture/controller audit remain external.
'''
s=Path('/tmp/validate-uf-whole-restore.py').read_text().replace("a=f/'witnesses/uf_whole_restore';modules=['SourceUfDryCallRestoreReferences','SourceUfInsertionRestoreRun']","a=f/'witnesses/uf_normalized_restore';modules=['SourceUfNormalizedRows','SourceUfHelperNormalizedRows']").replace('len(roots)==2','len(roots)==3').replace('UF_WHOLE_RESTORE_SOURCE_BINDING.json','UF_NORMALIZED_RESTORE_SOURCE_BINDING.json')
a=s.index('review=');z=s.index("\n(a/'SOURCE_SCOPE_REVIEW.md')",a);s=s[:a]+'review='+repr(review)+s[z:]
a=s.index('for name in [');z=s.index(':\n raw=',a)
s=s[:a]+"for name in ['make-uf-normalized-rows.py','make-uf-helper-normalized.py','prepare-uf-normalized-register.py','lnf-uf-normalized-register.py','lnf-uf-normalized-register.log','prepare-uf-normalized-validator.py','validate-uf-normalized.py','lnf-uf-normalized-rows-1.log','lnf-uf-helper-normalized-1.log']"+s[z:]
s=s.replace('Validated two actual UF whole-helper observation roots','Validated three actual UF normalized-helper roots')
Path('/tmp/validate-uf-normalized.py').write_text(s)
