"""Independent raw evidence checks for the exact replay-characterization audit."""
from pathlib import Path
import hashlib,json,re,zipfile

def validate(h):
 root=h.parents[2];out=h/'R14_replay_remote_pending';result=out/'retrieved'
 def read(p):return json.loads(p.read_text(encoding='utf-8-sig'))
 def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
 spec=read(out/'spec.json');launch=read(out/'launch.json');retrieval=read(out/'retrieval.json');a=read(result/'audit.json')
 assert retrieval['source_hashes_matched'] and retrieval['standing_BFS_111_authorization'] and not retrieval['watcher_installed']
 assert sha(result/'results.zip')==retrieval['archive_sha256']
 assert sha(out/'sources.zip')==launch['archive_sha256']==read(out/'transport.json')['archive_sha256']
 assert sha(h/'run_r14_replay_remote.py')==sha(result/'run_r14_replay_remote.py')==launch['driver_sha256']==a['driver_sha256']
 assert a['status']=='passed' and a['source_build_fresh'] and a['modules']==spec['modules'] and len(a['modules'])==15
 assert a['toolchain']==spec['toolchain']=='leanprover/lean4:v4.35.0-rc3'
 assert 'version 4.35.0-rc3,' in a['lean_version'] and '470d5ce1400764999581fd26d5d72b00d990b0f4' in a['lean_version']
 assert a['source_sha256']==spec['source_sha256']
 assert a['kernel_replay']['status']=='passed' and a['kernel_replay']['fresh'] and a['kernel_replay']['includes_imports']
 assert a['kernel_replay']['root']==spec['root']=='ReplayFourPoint'
 assert a['budget']==read(result/'budget.json') and a['budget']['process_tree_quotas_verified']
 assert a['budget']['memory_max_bytes']==spec['memory_max_bytes']==3999997952 and a['budget']['swap_max_bytes']==0
 assert 0<a['peak_cgroup_memory_bytes']<=3999997952 and a['elapsed_seconds']<900
 terminal=read(result/'terminal_unit.json');assert terminal['MainPID']=='0' and terminal['ActiveState'] in ('inactive','failed')
 assert read(result/'progress.json')['status']=='passed'
 names={}
 with zipfile.ZipFile(out/'sources.zip') as submitted,zipfile.ZipFile(result/'results.zip') as received:
  assert submitted.testzip() is None and received.testzip() is None
  metadata_sources={file:received.read('build/'+file) for file in ('AuditAxioms.lean','AuditTypes.lean')}
  for module,digest in spec['source_sha256'].items():
   source=root/spec['source_origins'][module]
   assert sha(source)==sha(result/'source'/(module+'.lean'))==digest
   assert hashlib.sha256(submitted.read('source/'+module+'.lean')).hexdigest()==digest
   assert hashlib.sha256(received.read('source/'+module+'.lean')).hexdigest()==digest
   assert hashlib.sha256(received.read('build/'+module+'.lean')).hexdigest()==digest
   assert 'build/'+module+'.olean' in received.namelist()
   text=source.read_text(encoding='utf-8')
   assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|elab|macro|syntax|implemented_by|extern)\b|debug\.',text)
   if module in spec['new_module_theorems']:
    ns=re.findall(r'^namespace ([A-Za-z0-9_.]+)\s*$',text,re.M);assert len(ns)==1
    names[module]=[ns[0]+'.'+n for n in re.findall(r'^theorem ([A-Za-z0-9_]+)',text,re.M)]
    assert len(names[module])==spec['new_module_theorems'][module]
 assert names==a['theorem_names'];flat=[n for m in names for n in names[m]]
 assert len(flat)==len(set(flat))==a['new_theorems']==spec['new_theorems']==12
 imports='import ReplayFourPoint\n'
 generated={'AuditAxioms.lean':imports+''.join('#print axioms '+n+'\n' for n in flat),
  'AuditTypes.lean':imports+'set_option format.width 140\n'+''.join('#check @'+n+'\n' for n in flat)}
 for file,source in generated.items():
  assert metadata_sources[file].decode('utf-8')==source
  assert hashlib.sha256(metadata_sources[file]).hexdigest()==a['metadata_source_sha256'][file]
 raw=(result/'axioms.log').read_text(encoding='utf-8');parsed={}
 for name in flat:
  found=re.findall("'"+re.escape(name)+r"' (?:depends on axioms: \[([^]]*)\]|(does not depend on any axioms))",raw)
  assert len(found)==1,name
  used=[s.strip() for s in found[0][0].split(',') if s.strip()]
  assert set(used)<={'propext','Classical.choice','Quot.sound'};parsed[name]=used
 assert parsed==a['axioms']
 types=(result/'types.log').read_text(encoding='utf-8');assert types==a['literal_types']
 for name in flat:assert re.search(r'(?m)^@?'+re.escape(name)+r'(?=[\s:])',types),name
 assert (result/'kernel.log').exists() and a['scope']==spec['scope']
 assert not a['whole_paper_verified'] and a['new_proof_credit']==0
 return a
