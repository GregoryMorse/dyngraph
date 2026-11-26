"""Plan conflict-safe LNF integration using the last integrated checkpoint as base."""
from __future__ import annotations
import argparse,json,hashlib,subprocess,tarfile,shutil
from pathlib import Path
FORMAL=Path(__file__).resolve().parent.parent
ROOT=FORMAL.parent.parent

def read(p): return json.loads(p.read_text(encoding='utf-8-sig'))
def digest(p):
 if not p.is_file(): return None
 h=hashlib.sha256()
 with p.open('rb') as f:
  while b:=f.read(1024*1024): h.update(b)
 return h.hexdigest()
def scoped(n):
 return (n.startswith(('lnf/formal/','lnf_paper/')) and not n.startswith(('lnf/formal/server_grind/','lnf/formal/tools/')) and n!='lnf/formal/AGENTS.md') or n.startswith('enum_paper/formal/') or n in {'dfs.py','graph.py'} or (n.startswith('lnf/lnf_') and n.endswith('.py'))
def names(repo): return set(subprocess.check_output(['git','-C',str(repo),'ls-tree','-r','--name-only','HEAD'],text=True).splitlines())
def main():
 p=argparse.ArgumentParser(); p.add_argument('--receipt',type=Path,default=FORMAL/'.lake/server_grind/latest_local.json'); args=p.parse_args()
 receipt=read(args.receipt); assert receipt['verified'] and receipt['hashes_checked']
 checkpoint=Path(receipt['checkout']); out=FORMAL/'.lake/server_grind/integrations'/receipt['checkpoint']; out.mkdir(parents=True,exist_ok=True)
 previous_path=FORMAL/'.lake/server_grind/latest_integrated.json'
 if previous_path.exists():
  previous=read(previous_path); compare=Path(previous['checkout']); assert subprocess.check_output(['git','-C',str(compare),'rev-parse','HEAD'],text=True).strip()==previous['commit']
  if previous['checkpoint']==receipt['checkpoint']:
   assert previous['commit']==receipt['commit']
   print(json.dumps({'checkpoint':receipt['checkpoint'],'already_integrated':True,'preflight_preserved':True},indent=2)); return
  previous_plan=read(Path(previous['backup']).parent/'preflight.json'); original=Path(previous_plan['baseline_repo'])
 else:
  original=out/'baseline_repo'; original.mkdir(exist_ok=True); packet=out/'baseline.tar'
  if not packet.exists(): subprocess.run(['git','-C',str(checkpoint),'archive','--format=tar','--output',str(packet),'lnf-baseline'],check=True)
  with tarfile.open(packet) as archive:
   for member in archive:
    path=(original/member.name).resolve(); assert path.is_relative_to(original.resolve())
    if member.isdir(): path.mkdir(parents=True,exist_ok=True)
    else:
     assert member.isfile(); path.parent.mkdir(parents=True,exist_ok=True)
     with archive.extractfile(member) as src,path.open('wb') as dst: shutil.copyfileobj(src,dst,1024*1024)
  compare=original
 rows=[]; conflicts=[]
 after_names=names(checkpoint)
 before_names=names(compare) if (compare/'.git').exists() else {p.relative_to(compare).as_posix() for p in compare.rglob('*') if p.is_file()}
 for name in sorted(filter(scoped,after_names|before_names)):
  before,local,after=digest(compare/name),digest(ROOT/name),digest(checkpoint/name)
  if after==before: continue
  action='unsupported_deletion' if after is None else 'already_current' if local==after else 'apply' if local==before else 'conflict'
  row={'path':name,'baseline_sha256':before,'local_sha256':local,'checkpoint_sha256':after,'action':action}; rows.append(row)
  if action in ('conflict','unsupported_deletion'): conflicts.append(row)
 report=read(checkpoint/'lnf/formal/verification_report.json'); local_report=read(FORMAL/'verification_report.json')
 value={'checkpoint':receipt['checkpoint'],'commit':receipt['commit'],'baseline_repo':str(original),'comparison_base_repo':str(compare),'checkout':str(checkpoint),'rows':rows,'conflicts':conflicts,'local_report_sources':len(local_report['source_sha256']),'local_report_roots':len(local_report['audited_roots']),'remote_report_sources':len(report['source_sha256']),'remote_report_roots':len(report['audited_roots'])}
 (out/'preflight.json').write_text(json.dumps(value,indent=2)+'\n',encoding='utf-8')
 print(json.dumps({'checkpoint':value['checkpoint'],'comparison_base_repo':str(compare),'changed_files':len(rows),'apply_files':sum(r['action']=='apply' for r in rows),'conflicts':conflicts,'new_lean_files':sum(r['path'].endswith('.lean') and r['baseline_sha256'] is None for r in rows),'preflight':str(out/'preflight.json')},indent=2))
if __name__=='__main__': main()
