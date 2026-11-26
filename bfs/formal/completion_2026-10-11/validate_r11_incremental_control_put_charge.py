"""Reconcile incremental actual control/single-put sources,types and allowed axioms."""
from pathlib import Path
import hashlib,json,re,zipfile
from validate_r11_incremental_owned_put_charge import validate as validate_owned_put

def validate(h,attempt=671):
 root=h.parents[2];out=h/f'R11_native_step_screen_{attempt}'
 def read(p):return json.loads(p.read_text(encoding='utf-8-sig'))
 def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
 assert validate_owned_put(h,669)==read(h/'R11_incremental_owned_put_charge_validation_669.json')
 base=read(h/'R06_R11_remote_668_spec.json');old=read(h/'R06_R11_remote_669_spec.json')
 spec=read(out/'spec.json');launch=read(h/f'R06_R11_remote_{attempt}_launch.json');report=read(out/'screen.json')
 assert spec==read(h/f'R06_R11_remote_{attempt}_spec.json')
 assert report['status']=='passed_source_screen_not_acceptance' and not report['full_kernel_invoked'] and report['new_proof_credit']==0
 assert report['source_build_mode']==spec['source_build_mode']=='incremental_hash_pinned_predecessor_reuse_not_fresh_audit'
 assert not report['fresh_all_candidate_source_build'] and not spec['fresh_all_candidate_source_build']
 assert report['driver_sha256']==launch['driver_sha256']==sha(h/f'run_r06_r11_remote_{attempt}.py')
 assert report['toolchain']=='leanprover/lean4:v4.35.0-rc3' and '470d5ce1400764999581fd26d5d72b00d990b0f4' in report['lean_version']
 fresh=['WordHashCommonBackendOwnedPutPhysicalCharge','WordHashCommonBackendControlPutPhysicalCharge','WordHashCommonBackendSinglePutPhysicalCharge']
 assert report['compiled_modules']==spec['fresh_source_modules']==fresh
 assert report['reused_modules']==spec['reused_modules']==base['new_modules'] and len(report['reused_modules'])==25
 assert spec['new_modules']==base['new_modules']+fresh and len(spec['new_modules'])==28
 assert not report['failed_modules'] and not report['skipped_modules'] and not report['whole_paper_verified']
 assert spec['reused_source_build_attempt']==report['reused_source_build_attempt']==668
 assert spec['reused_source_build_folder']==base['remote_folder']
 assert spec['reused_results_archive_sha256']==sha(h/'R11_native_step_screen_668/results.zip')
 assert spec['reused_input_archive_sha256']==base['archive_sha256']
 assert spec['reused_driver_sha256']==sha(h/'run_r06_r11_remote_668.py')
 assert report['reused_olean_sha256']==spec['reused_olean_sha256']
 for key in ['baseline_source_sha256','baseline_olean_sha256','baseline_source_results_sha256']:assert spec[key]==base[key]
 for module,digest in old['source_sha256'].items():assert spec['source_sha256'][module]==digest
 assert sha(out/'SCOPE.md')==spec['scope_sha256']
 budget=read(out/'budget.json');assert budget['process_tree_quotas_verified']
 assert (budget['memory_max_bytes'],budget['swap_max_bytes'],budget['hard_wall_seconds'])==(8000000000,0,3600)
 assert sum(budget['research_unit_limits'].values())==8000000000 and budget['pids_max']<=512
 assert 0<report['peak_cgroup_memory_bytes']<=8000000000 and 0<report['elapsed_seconds']<3600
 assert read(out/'terminal_unit.json')['MainPID']=='0'
 assert sha(out/'results.zip')==read(h/f'R06_R11_remote_{attempt}_retrieval.json')['archive_sha256']
 assert sha(out/'submitted_sources.zip')==spec['archive_sha256']==launch['archive_sha256']
 metadata=report['metadata'];assert metadata['theorem_count']==106 and metadata['theorem_names']==spec['theorem_names']
 names=[name for module in spec['new_modules'] for name in spec['theorem_names'][module]]
 assert len(names)==len(set(names))==106 and set(metadata['axioms'])==set(names)
 with zipfile.ZipFile(out/'results.zip') as z,zipfile.ZipFile(out/'submitted_sources.zip') as source_zip,zipfile.ZipFile(h/'R11_native_step_screen_668/results.zip') as oldzip:
  assert z.testzip() is None and source_zip.testzip() is None and oldzip.testzip() is None
  assert json.loads(z.read('screen.json'))==report
  raw=z.read('axioms_all.log').decode('utf-8');types=z.read('types_all.log').decode('utf-8').replace('\r\n','\n')
  assert types==metadata['literal_types']
  for module,digest in spec['source_sha256'].items():
   data=z.read('source/'+module+'.lean');assert data==source_zip.read('source/'+module+'.lean')
   assert hashlib.sha256(data).hexdigest()==digest==report['source_sha256'][module]
   text=data.decode('utf-8');ns=re.findall(r'^namespace ([A-Za-z0-9_.]+)\s*$',text,re.M);assert len(ns)==1
   parsed=[ns[0]+'.'+name for name in re.findall(r"^theorem ([\w.']+)(?=\s|\()",text,re.M)];assert parsed==spec['theorem_names'][module]
   assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|elab|macro|syntax|implemented_by|extern)\b|debug\.',text)
   assert not re.search(r'set_option\s+(maxRecDepth|maxHeartbeats|maxMemory)',text)
   binary=z.read('new_oleans/'+module+'.olean');assert binary
   if module in spec['reused_modules']:
    assert data==oldzip.read('source/'+module+'.lean') and digest==base['source_sha256'][module]
    assert binary==oldzip.read('new_oleans/'+module+'.olean')
    assert hashlib.sha256(binary).hexdigest()==spec['reused_olean_sha256'][module]
    assert 'compile_'+module+'.log' not in z.namelist()
   else:assert z.read('compile_'+module+'.log')==b''
  for name in names:
   assert re.search(r'(?m)^@?'+re.escape(name)+r'(?=[\s:])',types),name
   found=re.findall("'"+re.escape(name)+r"' (?:depends on axioms: \[([^]]*)\]|(does not depend on any axioms))",raw);assert len(found)==1
   used=[s.strip() for s in found[0][0].split(',') if s.strip()]
   assert used==metadata['axioms'][name] and set(used)<={'propext','Classical.choice','Quot.sound'}
   previous=read(h/'R11_native_step_screen_669/screen.json')['metadata']['axioms']
   if name in previous:assert used==previous[name]
 return dict(status='passed_incremental_nonaccepting_control_single_put_source_type_axiom_reconciliation',attempt=attempt,
  fresh_source_modules=3,fresh_statements=11,new_source_modules=2,new_statements=8,reused_source_modules=25,reused_statements=95,
  total_metadata_statements=106,reused_predecessor_attempt=668,results_archive_sha256=sha(out/'results.zip'),report_sha256=sha(out/'screen.json'),
  same_physical_Core_body_link_requires_explicit_inactive_tag_and_counter_equalities=True,
  whole_Core_Step_or_History_charge_transfer_proved=False,fresh_whole_source_audit=False,full_imported_kernel_passed=False,
  new_accepted_proof_credit=0,registered_inventory_updated=False,whole_paper_verified=False)
