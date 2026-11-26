"""Reconcile reviewed native charge extensions without claiming whole-source/kernel acceptance."""
from pathlib import Path
import hashlib,json,re,zipfile
from functools import cache

@cache
def validate(h,attempt):
 root=h.parents[2];out=h/f'R11_native_step_screen_{attempt}'
 def read(p):return json.loads(p.read_text(encoding='utf-8-sig'))
 def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
 spec=read(out/'spec.json');previous=spec['native_charge_extension_predecessor_attempt'];assert previous<attempt
 if previous==674:
  from validate_r11_incremental_unlink_charge import validate as check_previous
  assert check_previous(h,674)==read(h/'R11_incremental_unlink_charge_validation_674.json')
 else:assert validate(h,previous)==read(h/f'R11_native_charge_extension_validation_{previous}.json')
 cache_attempt=spec['reused_source_build_attempt'];assert cache_attempt<attempt
 base=read(h/f'R06_R11_remote_{cache_attempt}_spec.json');old=read(h/f'R06_R11_remote_{previous}_spec.json')
 if cache_attempt!=668:
  assert validate(h,cache_attempt)==read(h/f'R11_native_charge_extension_validation_{cache_attempt}.json')
  cache_review=read(root/spec['source_cache_review'])
  assert sha(root/spec['source_cache_review'])==spec['source_cache_review_sha256']
  assert cache_review['status']=='reviewed_exact_source_object_cache_refresh_for_development_only'
  assert cache_review['prepared_attempt']<=attempt and cache_review['cache_attempt']==cache_attempt
  assert cache_review['unchanged_source_hashes']==base['source_sha256']
  assert cache_review['unchanged_theorem_names']==base['theorem_names']
  assert cache_review['cache_validation']==read(h/f'R11_native_charge_extension_validation_{cache_attempt}.json')
  assert cache_review['no_changed_module_reused'] and cache_review['all_literal_types_and_allowed_axioms_rechecked']
  assert cache_review['final_fresh_whole_source_and_imported_kernel_gate_unchanged']
  assert not cache_review['limits_changed'] and not cache_review['whole_paper_verified'] and cache_review['new_accepted_proof_credit']==0
 review=read(root/spec['native_charge_extension_review'])
 assert sha(root/spec['native_charge_extension_review'])==spec['native_charge_extension_review_sha256']
 assert review==read(out/'extension_review.json') and review['predecessor_attempt']==previous
 assert not review['limits_changed'] and not review['whole_paper_verified'] and review['new_accepted_proof_credit']==0
 assert not review['full_imported_kernel_invoked'] and review['required_final_fresh_source_and_kernel_gate_unchanged']
 current=read((root/spec['native_charge_extension_review']).parent/'manifest.json')
 assert set(current['sources'])==set(review['new_modules'])
 for module,e in current['sources'].items():
  assert sha(root/e['path'])==e['sha256']==spec['source_sha256'][module]
 launch=read(h/f'R06_R11_remote_{attempt}_launch.json');report=read(out/'screen.json')
 assert spec==read(h/f'R06_R11_remote_{attempt}_spec.json')
 assert report['status']=='passed_source_screen_not_acceptance' and not report['full_kernel_invoked'] and report['new_proof_credit']==0
 assert report['source_build_mode']==spec['source_build_mode']=='incremental_hash_pinned_predecessor_reuse_not_fresh_audit'
 assert not report['fresh_all_candidate_source_build'] and not spec['fresh_all_candidate_source_build']
 assert report['driver_sha256']==launch['driver_sha256']==sha(h/f'run_r06_r11_remote_{attempt}.py')
 assert report['toolchain']=='leanprover/lean4:v4.35.0-rc3' and '470d5ce1400764999581fd26d5d72b00d990b0f4' in report['lean_version']
 assert spec['new_modules']==old['new_modules']+review['new_modules']
 fresh=[module for module in spec['new_modules'] if module not in base['new_modules']]
 assert report['compiled_modules']==spec['fresh_source_modules']==fresh
 assert report['reused_modules']==spec['reused_modules']==base['new_modules']
 assert not report['failed_modules'] and not report['skipped_modules'] and not report['whole_paper_verified']
 assert spec['reused_source_build_attempt']==report['reused_source_build_attempt']==cache_attempt
 assert spec['reused_source_build_folder']==base['remote_folder']
 assert spec['reused_results_archive_sha256']==sha(h/f'R11_native_step_screen_{cache_attempt}/results.zip')
 assert spec['reused_input_archive_sha256']==base['archive_sha256']
 assert spec['reused_driver_sha256']==sha(h/f'run_r06_r11_remote_{cache_attempt}.py')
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
 metadata=report['metadata'];total=review['total_statements'];names=[name for module in spec['new_modules'] for name in spec['theorem_names'][module]]
 assert metadata['theorem_count']==len(names)==len(set(names))==total and metadata['theorem_names']==spec['theorem_names']
 assert set(metadata['axioms'])==set(names)
 assert sum(len(spec['theorem_names'][module]) for module in review['new_modules'])==review['new_statements']
 old_axioms=read(h/f'R11_native_step_screen_{previous}/screen.json')['metadata']['axioms']
 with zipfile.ZipFile(out/'results.zip') as z,zipfile.ZipFile(out/'submitted_sources.zip') as source_zip,zipfile.ZipFile(h/f'R11_native_step_screen_{cache_attempt}/results.zip') as oldzip:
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
   if name in old_axioms:assert used==old_axioms[name]
 return dict(status='passed_incremental_nonaccepting_reviewed_native_charge_extension',attempt=attempt,predecessor_attempt=previous,
  fresh_source_modules=len(fresh),fresh_statements=sum(len(spec['theorem_names'][module]) for module in fresh),
  new_source_modules=len(review['new_modules']),new_statements=review['new_statements'],reused_source_modules=len(base['new_modules']),
  reused_statements=sum(len(spec['theorem_names'][module]) for module in base['new_modules']),
  total_metadata_statements=total,reused_predecessor_attempt=cache_attempt,results_archive_sha256=sha(out/'results.zip'),report_sha256=sha(out/'screen.json'),
  scope=review['scope'],whole_Core_Step_or_History_charge_transfer_proved=False,
  fresh_whole_source_audit=False,full_imported_kernel_passed=False,new_accepted_proof_credit=0,
  registered_inventory_updated=False,whole_paper_verified=False)
