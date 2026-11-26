"""Integrate one immutable verified LNF checkpoint with three-way conflict checks."""
from __future__ import annotations
import argparse, hashlib, importlib.util, json, os, shutil, subprocess
from datetime import datetime, timezone
from pathlib import Path
FORMAL=Path(__file__).resolve().parent.parent
ROOT=FORMAL.parent.parent

def digest(path):
 if not path.is_file(): return None
 h=hashlib.sha256()
 with path.open('rb') as f:
  while b:=f.read(1024*1024): h.update(b)
 return h.hexdigest()

def read(p): return json.loads(p.read_text(encoding='utf-8-sig'))

def main():
 parser=argparse.ArgumentParser(description=__doc__); parser.add_argument('--preflight',type=Path,required=True); args=parser.parse_args()
 plan=read(args.preflight); checkout=Path(plan['checkout']); dest=args.preflight.resolve().parent; metadata=read(checkout.parent/'checkpoint.json')
 assert metadata['verified'] and metadata['commit']==plan['commit']
 assert subprocess.check_output(['git','-C',str(checkout),'rev-parse','HEAD'],text=True).strip()==metadata['commit']
 report=read(checkout/'lnf/formal/verification_report.json')
 assert report['toolchain']=='leanprover/lean4:v4.35.0-rc3'
 assert not plan['conflicts']
 prior=read(FORMAL/'verification_report.json')
 for name,sha in report['source_sha256'].items(): assert digest(checkout/name)==sha,name
 for root,axioms in prior['audited_roots'].items(): assert report['audited_roots'][root]==axioms,root
 for row in plan['rows']:
  target=(ROOT/row['path']).resolve(); assert target.is_relative_to(ROOT.resolve()) and not target.is_symlink()
  assert digest(target)==row['local_sha256'],('Local file changed after preflight',row['path'])
  assert digest(checkout/row['path'])==row['checkpoint_sha256']
 before={name:digest(ROOT/name) for name in report['source_sha256'] if name not in {row['path'] for row in plan['rows']}}
 for name,sha in before.items(): assert sha==report['source_sha256'][name],('Consumed local dependency diverged',name)
 backup=dest/'before_integration'; backup.mkdir(exist_ok=True)
 for row in plan['rows']:
  if row['action']=='already_current': continue
  target=ROOT/row['path']; saved=backup/row['path']
  if target.is_file():
   saved.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(target,saved)
   assert digest(saved)==row['local_sha256']
 corrections=read(checkout/'lnf/formal/CORRECTIONS.json')['revisions'] if (checkout/'lnf/formal/CORRECTIONS.json').exists() else []
 for correction in corrections:
  name=correction['path']; assert digest(checkout/name)==correction['current_sha256']
  assert all(root in report['audited_roots'] for root in correction['proof_roots'])
  original=Path(plan['baseline_repo'])/name; assert digest(original)==correction['original_sha256']
  # Original manuscript editions are private: keep them in the ignored lnf_paper/ tree.
  preserved=ROOT/'lnf_paper'/'private_history'/'lnf'/'formal'/'original_editions'/metadata['baseline_commit']/name
  preserved.parent.mkdir(parents=True,exist_ok=True)
  if preserved.exists(): assert digest(preserved)==correction['original_sha256']
  else: shutil.copyfile(original,preserved)
 applied=[]
 for row in sorted(plan['rows'],key=lambda r:r['path']=='lnf/formal/verification_report.json'):
  if row['action']=='already_current': continue
  target=ROOT/row['path']; target.parent.mkdir(parents=True,exist_ok=True)
  temp=target.with_name(target.name+'.checkpoint-import-tmp')
  shutil.copyfile(checkout/row['path'],temp); assert digest(temp)==row['checkpoint_sha256']; os.replace(temp,target); applied.append(row['path'])
 spec=importlib.util.spec_from_file_location('integrated_lnf_check',FORMAL/'check.py'); check=importlib.util.module_from_spec(spec); spec.loader.exec_module(check)
 sources=check.dependency_sources(); actual={p.relative_to(ROOT).as_posix():digest(p) for p in sources}
 assert actual==report['source_sha256'],'Imported dependency closure differs from the immutable audited snapshot'
 for name,sha in report['ledger_tools_sha256'].items(): assert digest(FORMAL/name)==sha,name
 assert digest(FORMAL/'claims.json')==report['claims_sha256']
 for name,sha in report['papers_sha256'].items(): assert digest(ROOT/name)==sha,name
 inventory=subprocess.run([os.sys.executable,str(FORMAL/'inventory.py'),'--check'],cwd=FORMAL,capture_output=True,text=True)
 (dest/'inventory_check.log').write_text(inventory.stdout+inventory.stderr,encoding='utf-8'); assert inventory.returncode==0,inventory.stdout+inventory.stderr
 gates={}
 for job in ('reducible','all'):
  result=subprocess.run([os.sys.executable,str(FORMAL/'inventory.py'),'--check','--require-complete',job],cwd=FORMAL,capture_output=True,text=True)
  (dest/('completion_'+job+'.log')).write_text(result.stdout+result.stderr,encoding='utf-8'); gates[job]={'exit_code':result.returncode,'complete':result.returncode==0}
 assert gates['reducible']['complete']==report['paper_fully_verified']['red']
 assert gates['all']['complete']==all(report['paper_fully_verified'].values())
 value={'checkpoint':metadata['checkpoint'],'commit':metadata['commit'],'integrated_at_utc':datetime.now(timezone.utc).isoformat(),'checkout':str(checkout),'applied_files':applied,'sources':len(actual),'audited_roots':len(report['audited_roots']),'prior_roots_preserved':len(prior['audited_roots']),'toolchain':report['toolchain'],'all_local_source_hashes_match_remote_kernel_audit':True,'original_checker_and_resource_files_unchanged':True,'original_editions_preserved':True,'new_local_kernel_build_performed':False,'verification_basis':'Pinned Lean remote immutable full audit plus exact local dependency/source/claim/paper/tool hashes and original inventory checks','counts':report['counts'],'paper_fully_verified':report['paper_fully_verified'],'completion_gates':gates,'backup':str(backup)}
 (dest/'INTEGRATED.json').write_text(json.dumps(value,indent=2)+'\n')
 (FORMAL/'.lake/server_grind/latest_integrated.json').write_text(json.dumps(value,indent=2)+'\n')
 print(json.dumps({k:v for k,v in value.items() if k!='applied_files'},indent=2)); print('Applied files:',len(applied))

if __name__=='__main__': main()
