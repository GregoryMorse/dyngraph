from pathlib import Path
import sys,hashlib,json,re,zipfile
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from round_hygiene import declarations
from resource_limits import require_memory_budget
require_memory_budget(history=False)
attempt=int(sys.argv[1]);assert 1<=attempt<=12
if attempt>6:
    review=json.loads((here/'INITIALIZER_JOIN_STRATEGY_REVIEW.json').read_bytes())
    assert attempt in review['next_approach_submissions'] and review['after_submission']==6
    assert not review['counter_reset'] and not review['targets_weakened'] and review['resource_caps_unchanged']
    assert hashlib.sha256((here/'INITIALIZER_JOIN_STRATEGY_REVIEW.md').read_bytes()).hexdigest()==review['review_sha256']
    snapshot=here/'INITIALIZER_JOIN_REVIEW_SOURCES.json'
    assert hashlib.sha256(snapshot.read_bytes()).hexdigest()==review['source_snapshot_sha256']
    for module,item in json.loads(snapshot.read_bytes()).items():
        current=json.loads(json.dumps(declarations((here/(module+'.lean')).read_bytes())))
        assert all(current.get(name)==target for name,target in item['targets'].items())
    assert hashlib.sha256((here/'INITIALIZER_JOIN_TARGETS.json').read_bytes()).hexdigest()==review['frozen_target_sha256']
prior={}
for name in ['REGISTRATION_BATCH_ACCEPTED','INITIAL_SEARCH_ACCEPTED','INITIAL_DISCOVERY_ACCEPTED']:
    r=json.loads((here/(name+'.json')).read_bytes())
    p=here.parents[2]/r['sources_path']
    assert hashlib.sha256(p.read_bytes()).hexdigest()==r['sources_sha256']
    for m,item in json.loads(p.read_bytes())['sources'].items():
        assert m not in prior or prior[m]==item
        prior[m]=item
new=[p.stem for p in here.glob('PaperInitializer*.lean')]
sources={};names={};order=[]
def visit(m):
    if m=='Std' or m in sources:return
    p=here/(m+'.lean' if m in new else prior[m]['path'])
    b=p.read_bytes();h=hashlib.sha256(b).hexdigest()
    assert b.startswith(b'module\n') and len(b.splitlines())<=10000
    if m not in new:assert h==prior[m]['sha256']
    s=b.decode('utf-8')
    assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|implemented_by|extern)\b',s)
    for dep in re.findall(r'^public import (\w+)\s*$',s,re.M):visit(dep)
    ns=re.findall(r'^namespace ([\w.]+)',s,re.M);assert len(ns)==1
    names[m]=[ns[0]+'.'+n for n in re.findall(r'^theorem (\w+)',s,re.M)]
    sources[m]={'path':p.relative_to(here).as_posix(),'sha256':h};order.append(m)
visit('PaperInitializerMean')
assert set(new)<=set(order)
priorLaunch=json.loads((here/'evidence/registrationbatch_05/launch.json').read_bytes())
priorResult=here/'evidence/registrationbatch_05/result.json'
manifest=dict(schema_version=1,toolchain='leanprover/lean4:v4.35.0-rc3',dependency_order=order,sources=sources,theorem_names=names,roots=['PaperInitializerMean'],source_pairs={},full_expected_runtime_proved=False,whole_paper_verified=False,
    task='D3 complete-initializer draft diagnostics. No whole-initializer theorem or acceptance claimed.',
    reuse_fresh_dependencies={'folder':priorLaunch['folder'],'input_sha256':priorLaunch['input_sha256'],'result_sha256':hashlib.sha256(priorResult.read_bytes()).hexdigest()})
out=here/'evidence'/f'initializerjoin_{attempt:02d}';out.mkdir(exist_ok=False)
(out/'sources.json').write_bytes((json.dumps(manifest,indent=2)+'\n').encode())
(out/'draft_targets.json').write_bytes((json.dumps({'status':'draft_diagnostic_only','whole_initializer_proved':False,'main_target':'bfs/formal/paper/INITIALIZER_JOIN_TARGETS.json','declarations':{m:declarations((here/sources[m]['path']).read_bytes()) for m in new}},indent=2)+'\n').encode())
with zipfile.ZipFile(out/'sources.zip','w',zipfile.ZIP_DEFLATED) as z:
    z.writestr('sources.json',json.dumps(manifest,indent=2)+'\n')
    for m,item in sources.items():z.writestr('source/'+m+'.lean',(here/item['path']).read_bytes())
print({'modules':len(order),'new_theorems':sum(len(names[m]) for m in new),'draft_snapshot_created':True})
