"""Fetch a verified LNF checkpoint, pin its receipt, and optionally integrate it.

Windows invocation must use tools/memory_exec.py. All stages run in the same
bounded Python tree and shared mutex; automatic pulls cannot change the pin.
Conflicts stop integration. Original checkers and completion gates are preserved.
"""
from __future__ import annotations
import argparse,hashlib,importlib.util,json,runpy,sys
from datetime import datetime,timezone
from pathlib import Path
FORMAL=Path(__file__).resolve().parent.parent
ROOT=FORMAL.parent.parent

def read(p): return json.loads(p.read_text(encoding='utf-8-sig'))
def stage(name,args=()):
 path=Path(__file__).with_name(name+'.py'); prior=sys.argv
 try:
  sys.argv=[str(path),*map(str,args)]
  runpy.run_path(str(path),run_name='lnf_sync_'+name)['main']()
 finally: sys.argv=prior

def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  while b:=f.read(1024*1024): h.update(b)
 return h.hexdigest()

def check_current(receipt):
 report=read(FORMAL/'verification_report.json')
 assert report['toolchain']=='leanprover/lean4:v4.35.0-rc3'
 spec=importlib.util.spec_from_file_location('lnf_sync_identity_check',FORMAL/'check.py'); check=importlib.util.module_from_spec(spec); spec.loader.exec_module(check)
 actual={p.relative_to(ROOT).as_posix():digest(p) for p in check.dependency_sources()}
 assert actual==report['source_sha256'],'Local consumed sources changed since integration'
 for n,sha in report['ledger_tools_sha256'].items(): assert digest(FORMAL/n)==sha,n
 for n,sha in report['papers_sha256'].items(): assert digest(ROOT/n)==sha,n
 assert digest(FORMAL/'claims.json')==report['claims_sha256']
 assert report['source_sha256']==read(Path(receipt['checkout'])/'lnf/formal/verification_report.json')['source_sha256']

def main():
 parser=argparse.ArgumentParser(description=__doc__); parser.add_argument('--integrate',action='store_true'); args=parser.parse_args()
 prior_path=FORMAL/'.lake/server_grind/latest_integrated.json'; prior=read(prior_path) if prior_path.exists() else None
 stage('pull')
 receipt=read(FORMAL/'.lake/server_grind/latest_local.json'); assert receipt['verified'] and receipt['hashes_checked']
 journal=FORMAL/'.lake/server_grind/checkins'/datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ'); journal.mkdir(parents=True,exist_ok=False)
 pin=journal/'FETCHED.json'; pin.write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
 if prior: (journal/'PRIOR_INTEGRATED.json').write_text(json.dumps(prior,indent=2)+'\n',encoding='utf-8')
 value={'checkpoint':receipt['checkpoint'],'commit':receipt['commit'],'pinned_receipt':str(pin),'prior_checkpoint':prior['checkpoint'] if prior else None,'integrated':False}
 if args.integrate:
  if prior and prior['checkpoint']==receipt['checkpoint']:
   check_current(receipt); value.update(integrated=True,already_integrated=True,local_identity_checked=True)
  else:
   stage('preflight',['--receipt',pin])
   plan=FORMAL/'.lake/server_grind/integrations'/receipt['checkpoint']/'preflight.json'
   if read(plan)['conflicts']:
    value.update(conflicts=read(plan)['conflicts'],preflight=str(plan)); (journal/'RESULT.json').write_text(json.dumps(value,indent=2)+'\n',encoding='utf-8'); print(json.dumps(value,indent=2)); raise SystemExit(2)
   stage('integrate',['--preflight',plan]); value.update(integrated=True,preflight=str(plan),receipt=str(FORMAL/'.lake/server_grind/latest_integrated.json'))
 (journal/'RESULT.json').write_text(json.dumps(value,indent=2)+'\n',encoding='utf-8')
 (FORMAL/'.lake/server_grind/latest_checkin.json').write_text(json.dumps(value,indent=2)+'\n',encoding='utf-8'); print(json.dumps(value,indent=2))
if __name__=='__main__': main()
