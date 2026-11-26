"""Validate source/type/axiom evidence,explicitly without kernel acceptance."""
from pathlib import Path
import hashlib,json,re,zipfile

def validate(h):
 root=h.parents[2];out=h/'R11_native_step_screen_668'
 def read(p):return json.loads(p.read_text(encoding='utf-8-sig'))
 def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
 spec=read(out/'spec.json');launch=read(h/'R06_R11_remote_668_launch.json');report=read(out/'screen.json')
 assert spec==read(h/'R06_R11_remote_668_spec.json')
 assert report['status']=='passed_source_screen_not_acceptance' and not report['full_kernel_invoked'] and report['new_proof_credit']==0
 assert report['driver_sha256']==launch['driver_sha256']==sha(h/'run_r06_r11_remote_668.py')
 assert report['toolchain']=='leanprover/lean4:v4.35.0-rc3' and '470d5ce1400764999581fd26d5d72b00d990b0f4' in report['lean_version']
 assert report['compiled_modules']==spec['new_modules'] and not report['failed_modules'] and not report['skipped_modules']
 assert len(report['compiled_modules'])==25 and not report['whole_paper_verified']
 budget=read(out/'budget.json');assert budget['process_tree_quotas_verified']
 assert (budget['memory_max_bytes'],budget['swap_max_bytes'],budget['hard_wall_seconds'])==(8000000000,0,3600)
 assert sum(budget['research_unit_limits'].values())==8000000000 and budget['pids_max']<=512
 assert 0<report['peak_cgroup_memory_bytes']<=8000000000 and 0<report['elapsed_seconds']<3600
 assert read(out/'terminal_unit.json')['MainPID']=='0'
 assert sha(out/'results.zip')==read(h/'R06_R11_remote_668_retrieval.json')['archive_sha256']
 assert sha(out/'submitted_sources.zip')==spec['archive_sha256']==launch['archive_sha256']
 baseline=read(h/'R06_R11_remote_645_spec.json');binding=read(h/'R11_staged_source_646/source_artifact_binding.json')
 binaries=dict(baseline['cached_dependency_olean_sha256']);binaries.update(binding['fresh_olean_sha256'])
 assert spec['baseline_source_sha256']==baseline['source_sha256'] and spec['baseline_olean_sha256']==binaries
 assert spec['baseline_source_results_sha256']==binding['source_results_archive_sha256']
 metadata=report['metadata'];assert metadata['theorem_count']==95 and metadata['theorem_names']==spec['theorem_names']
 names=[name for module in spec['new_modules'] for name in spec['theorem_names'][module]]
 assert len(names)==len(set(names))==95 and set(metadata['axioms'])==set(names)
 with zipfile.ZipFile(out/'results.zip') as z,zipfile.ZipFile(out/'submitted_sources.zip') as source_zip:
  assert z.testzip() is None and source_zip.testzip() is None
  assert json.loads(z.read('screen.json'))==report
  raw=z.read('axioms_all.log').decode('utf-8');types=z.read('types_all.log').decode('utf-8').replace('\r\n','\n')
  assert types==metadata['literal_types']
  for module,digest in spec['source_sha256'].items():
   data=z.read('source/'+module+'.lean');assert data==source_zip.read('source/'+module+'.lean')
   assert hashlib.sha256(data).hexdigest()==digest==report['source_sha256'][module]
   text=data.decode('utf-8');ns=re.findall(r'^namespace ([A-Za-z0-9_.]+)\s*$',text,re.M);assert len(ns)==1
   parsed=[ns[0]+'.'+name for name in re.findall(r"^theorem ([\w.']+)(?=\s|\()",text,re.M)]
   assert parsed==spec['theorem_names'][module]
   assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|elab|macro|syntax|implemented_by|extern)\b|debug\.',text)
   assert z.read('new_oleans/'+module+'.olean')
   assert z.read('compile_'+module+'.log')==b''
  for name in names:
   assert re.search(r'(?m)^@?'+re.escape(name)+r'(?=[\s:])',types),name
   found=re.findall("'"+re.escape(name)+r"' (?:depends on axioms: \[([^]]*)\]|(does not depend on any axioms))",raw);assert len(found)==1
   used=[s.strip() for s in found[0][0].split(',') if s.strip()]
   assert used==metadata['axioms'][name] and set(used)<={'propext','Classical.choice','Quot.sound'}
 return dict(status='passed_nonaccepting_source_type_axiom_and_archive_reconciliation',attempt=668,compiled_source_modules=25,
  candidate_statements=95,step_statements=27,actual_frame_reader_statements=7,prefix_and_continuation_statements=10,history_statements=4,initialization_inner_statements=18,protected_full_initialization_statements=12,initial_continuation_and_initialized_history_statements=9,native_lookup_put_physical_charge_statements=8,
  results_archive_sha256=sha(out/'results.zip'),report_sha256=sha(out/'screen.json'),
  full_imported_kernel_passed=False,new_accepted_proof_credit=0,registered_inventory_updated=False,whole_paper_verified=False)
