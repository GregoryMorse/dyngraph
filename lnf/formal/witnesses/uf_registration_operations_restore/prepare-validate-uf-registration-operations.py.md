import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s=Path('/tmp/validate-uf-registration.py').read_text();s=s[:s.index('review=')]
s=s.replace("a=f/'witnesses/uf_caller_registration'","a=f/'witnesses/uf_registration_operations_restore'")
s=s.replace("b=json.loads((f/'UF_CALLER_REGISTRATION_SOURCE_BINDING.json')","b=json.loads((f/'UF_REGISTRATION_OPERATIONS_RESTORE_SOURCE_BINDING.json')")
s=s.replace("{'UF_CAPTURE_ADD_NODE_RESTORE_SOURCE_BINDING.json','UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'}","{'UF_CALLER_REGISTRATION_SOURCE_BINDING.json','UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'}").replace("prior=json.loads((f/'UF_CAPTURE_ADD_NODE_RESTORE_SOURCE_BINDING.json')","prior=json.loads((f/'UF_CALLER_REGISTRATION_SOURCE_BINDING.json')")
s=s.replace("modules=['SourceUfRegistrationDomain','SourceUfCallerRegistration']","modules=['SourceUfCallerRegistrationRestore']").replace('len(roots)==5','len(roots)==2')
Path('/tmp/validate-uf-registration-operations.py').write_text(s)
