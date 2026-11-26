import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/validate-uf-registration-operations.py').read_text();s=s[:s.index('review=')]
s=s.replace("a=f/'witnesses/uf_registration_operations_restore'","a=f/'witnesses/uf_registration_dfs_probe'")
s=s.replace("b=json.loads((f/'UF_REGISTRATION_OPERATIONS_RESTORE_SOURCE_BINDING.json')","b=json.loads((f/'UF_REGISTRATION_DFS_PROBE_SOURCE_BINDING.json')")
s=s.replace("{'UF_CALLER_REGISTRATION_SOURCE_BINDING.json','UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'}","{'UF_REGISTRATION_OPERATIONS_RESTORE_SOURCE_BINDING.json','UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'}")
s=s.replace("prior=json.loads((f/'UF_CALLER_REGISTRATION_SOURCE_BINDING.json')","prior=json.loads((f/'UF_REGISTRATION_OPERATIONS_RESTORE_SOURCE_BINDING.json')")
s=s.replace("modules=['SourceUfCallerRegistrationRestore']","modules=['SourceUfDfsLinkFrame','SourceUfRegistrationDfsProbe']")
s+='''assert len(b['prepared_candidate_dfs_statements_ast_sha256'])==3
for m,h in b['reused_insertion_proof_sources_sha256'].items():assert hashlib.sha256((f/'LNF/Reducible'/f'{m}.lean').read_bytes()).hexdigest()==h,m
'''
Path('/tmp/validate-uf-registration-dfs.py').write_text(s)
