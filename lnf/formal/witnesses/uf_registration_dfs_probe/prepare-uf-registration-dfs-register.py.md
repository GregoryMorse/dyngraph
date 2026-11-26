import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/lnf-uf-registration-operations-register.py').read_text()
s=s.replace("modules=['SourceUfCallerRegistrationRestore']","modules=['SourceUfDfsLinkFrame','SourceUfRegistrationDfsProbe']")
a=s.index('closed=');b=s.index('reader=',a)
s=s[:a]+'''closed='sourceCallerInsertionDfsRun_ufLinkFrame proves prepared UF link-list/row/outer-tuple roles90/91/92 survive complete actual incremental DFS, by reachable source statements and loop induction. sourceUfCaller_registrationDfsProbeSavedMemory composes original capture, exact selected registration, paired candidate edge insertion and actual DFS, deriving saved/outer memory, every native captured payload, original tuple/list/link-row contents, DFS tuple ownership and final caller storage.'
domain='Prepared UF correction, unchanged original. Ordinary BEFORE maintained DFS/successor storage, predecessor registry, admissible loop/self roles, lp/forest ownership and original payload/item typing; actual complete capture/registration/paired add/DFS. Existing SourceCallerInsertionDfsRun retains explicit entry Jungle, graph and all17 read domain; deriving this UF-specific semantic entry domain and full self/operand binding remains open. No desired AFTER frame or SourceOuterMemory premise. Fixed-vertex paper scope retained.'
residual='R01/D3/snapshot_binding partial. Next sourceUfDryRunExtend_savedInputs: model actual dry-run worklist/branch/for-loop sequence, induct actual iterations, compose UF find and fresh-set mutation frames to preserve derived native and outer saved inputs. Then fallback/full-sweep/rebuild, full restore helper order, candidate graph/fresh-key cleanup, direct/fallback/exception rejection and UF-specific DFS entry Jungle/read/operand derivation. D1/D2, repair/caller, totality, physical/cost/aliases, sorted rebuild and both papers remain open. Correction prepared/unapplied; original kernel witness retained.'
''' +s[b:]
s=s.replace("reader=(f/'source_uf_caller_registration_binding.py').read_text()","reader=(f/'source_uf_registration_operations_restore_binding.py').read_text()")
s=s.replace("reader=reader.replace('import source_uf_capture_add_node_restore_binding as preceding','import source_uf_caller_registration_binding as preceding')","reader=reader.replace('import source_uf_caller_registration_binding as preceding','import source_uf_registration_operations_restore_binding as preceding')")
s=s.replace("reader=reader.replace(\"name = 'UF_CAPTURE_ADD_NODE_RESTORE_SOURCE_BINDING.json'\",\"name = 'UF_CALLER_REGISTRATION_SOURCE_BINDING.json'\")","reader=reader.replace(\"name = 'UF_CALLER_REGISTRATION_SOURCE_BINDING.json'\",\"name = 'UF_REGISTRATION_OPERATIONS_RESTORE_SOURCE_BINDING.json'\")")
s=s.replace("reader=reader.replace(\"path=FORMAL/'UF_CALLER_REGISTRATION_SOURCE_BINDING.json'\",\"path=FORMAL/'UF_REGISTRATION_OPERATIONS_RESTORE_SOURCE_BINDING.json'\")","reader=reader.replace(\"path=FORMAL/'UF_REGISTRATION_OPERATIONS_RESTORE_SOURCE_BINDING.json'\",\"path=FORMAL/'UF_REGISTRATION_DFS_PROBE_SOURCE_BINDING.json'\")")
a=s.index("reader=reader.replace('Versioned");b=s.index('observed=',a)
s=s[:a]+'''reader=reader.replace('Versioned selected UF registration, actual operations and original forest/link restoration.', 'Versioned actual UF registration, candidate edge and incremental DFS saved-input protection.')
extra=Path('/tmp/uf-registration-dfs-ast-body.txt').read_text()
reader=reader.replace('    dfsRaw=',extra+'    dfsRaw=',1)
reader=reader.replace("        'proof_roots': ROOTS,", "        'proof_roots': ROOTS, 'prepared_candidate_dfs_statements_ast_sha256': [digest(n) for n in candidateStatements], 'reused_insertion_proof_sources_sha256': {m: hashlib.sha256((FORMAL/('LNF/Reducible/'+m+'.lean')).read_bytes()).hexdigest() for m in reusedProofs},")
(f/'source_uf_registration_dfs_probe_binding.py').write_text(reader)
subprocess.run(['python3',str(f/'source_uf_registration_dfs_probe_binding.py'),'--write'],check=True)
''' +s[b:]
s=s.replace("a=f/'witnesses/uf_registration_operations_restore'","a=f/'witnesses/uf_registration_dfs_probe'")
s=s.replace("['lnf-uf-registration-operations-1.log']","['lnf-uf-dfs-link-frame-1.log','lnf-uf-registration-dfs-1.log']")
s=s.replace('One changed module','Two changed modules').replace('one changed module','two changed modules').replace('One changed target','Two changed targets').replace('turn222','turn223')
s=s.replace('exact original forest/order and item parent/rank through selected registration, actual UF operations and forest/link restore','derived complete saved inputs through selected registration, paired candidate edge insertion and actual incremental DFS')
s=s.replace('Actual selected registration, UF operations and native forest/link restore composed;','Actual selected registration, paired edge insertion and complete incremental DFS composed;')
s=s.replace("'next_lemma':'sourceUfCaller_registrationDfsProbeSavedMemory'","'next_lemma':'sourceUfDryRunExtend_savedInputs'")
s=s.replace("'acceptance':'Derive exact original forest/order and old item parent/rank through selected registration and actual UF operations/restore, with no intermediate content certificates'","'acceptance':'Derive all captured native payload and outer tuple/link-list/row contents through actual registration, paired candidate add and incremental DFS; explicit adapter entry domain retained'")
Path('/tmp/lnf-uf-registration-dfs-register.py').write_text(s)
