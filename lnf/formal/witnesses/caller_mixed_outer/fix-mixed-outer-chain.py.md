import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('/tmp/lnf-mixed-outer-register.py');s=p.read_text()
s=s.replace("reader=reader.replace('import source_caller_retained_mixed_history_binding as preceding','import source_caller_retained_mixed_history_binding as preceding')","reader=reader.replace('import source_caller_rejected_outer_d3_binding as preceding','import source_caller_retained_mixed_history_binding as preceding')")
s=s.replace('reader=reader.replace("name = \'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json\'","name = \'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json\'")','reader=reader.replace("name = \'CALLER_REJECTED_OUTER_D3_SOURCE_BINDING.json\'","name = \'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json\'")')
p.write_text(s)
p=Path('lnf/formal/source_caller_mixed_outer_binding.py');s=p.read_text().replace('import source_caller_rejected_outer_d3_binding as preceding','import source_caller_retained_mixed_history_binding as preceding').replace("name = 'CALLER_REJECTED_OUTER_D3_SOURCE_BINDING.json'","name = 'CALLER_RETAINED_MIXED_HISTORY_SOURCE_BINDING.json'")
p.write_text(s)
