"""One explicit controller-branch submission; retain its bounded evidence history."""
from pathlib import Path
import json
import runpy
import sys
import re
import zipfile

H=Path(__file__).resolve().parent
ROOT=H.parents[2]
sys.path.insert(0,str(ROOT/'bfs/formal'))
from resource_limits import require_memory_budget
require_memory_budget()
mode,n=sys.argv[1],int(sys.argv[2])
component=sys.argv[3] if len(sys.argv)>3 else 'controller_branch'
assert component in ['controller_branch','ram_lookup_loop','ram_lookup_factored','ram_unlink_advance','ram_unlink_controller','ram_observation','ram_frame_control','ram_producer','ram_preparation']
assert mode in ['prepare','launch','observe','retrieve','refresh']
if mode!='refresh':
    sys.argv=[str(H/'r11_public_component.py'),mode,str(n)]+([component] if mode=='prepare' else [])
    try:
        runpy.run_path(sys.argv[0],run_name='__main__')
    except SystemExit as exc:
        if exc.code not in (None,0):
            raise
path=H/'C02_CONTROLLER_CARD.json'
card=json.loads(path.read_text(encoding='utf-8'))
branch=card.setdefault({'controller_branch':'branch_development','ram_lookup_loop':'lookup_loop_development',
    'ram_lookup_factored':'lookup_factored_development','ram_unlink_advance':'unlink_advance_development','ram_unlink_controller':'unlink_controller_development','ram_observation':'observation_development','ram_frame_control':'frame_control_development','ram_producer':'producer_development','ram_preparation':'preparation_development'}[component],
    dict(first_source_attempt={'controller_branch':946,'ram_lookup_loop':950,'ram_lookup_factored':962,'ram_unlink_advance':964,'ram_unlink_controller':971,'ram_observation':983,'ram_frame_control':991,'ram_producer':998,'ram_preparation':1021}[component],
        target='DynamicLexBFS.WordHashCommonBackendRAM'+('PreparationProgram' if component=='ram_preparation' else 'ProducerProgram' if component=='ram_producer' else 'SelectorProgram' if component=='ram_frame_control' else 'DecisionProgram' if component=='ram_observation' else 'UnlinkController' if component=='ram_unlink_controller' else 'UnlinkAdvance' if component=='ram_unlink_advance' else
            'LookupAdvance' if component=='controller_branch' else 'LookupController')+'.correct_cost',
        scope=('Two finite RAM branch sites only.' if component=='controller_branch' else
            'Finite lookup structured control,actual fuel termination,conditional exit and backward edge cost;source placement remains open.')+
            ' The six controller substeps remain open.'))
rows=[]
for folder in sorted((path for path in H.glob('R11_public_component_*') if path.is_dir()),
        key=lambda path:int(path.name.removeprefix('R11_public_component_'))):
    if not folder.is_dir() or not (folder/'launch.json').exists():
        continue
    number=int(folder.name.removeprefix('R11_public_component_'))
    if number<branch['first_source_attempt']:
        continue
    spec=json.loads((folder/'spec.json').read_text(encoding='utf-8'))
    if spec['component']!=component:
        continue
    row=dict(attempt=number,status='launched',
        spec=(folder/'spec.json').relative_to(ROOT).as_posix(),
        new_source_sha256={module:spec['source_sha256'][module] for module in spec['new_modules']})
    if (folder/'observation.json').exists():
        observed=json.loads((folder/'observation.json').read_text(encoding='utf-8'))
        row.update(status=observed['progress'].get('stage'),
            compiled=observed['progress'].get('compiled_modules',[]))
    if (folder/'retrieval.json').exists():
        row['results']=(folder/'results.zip').relative_to(ROOT).as_posix()
        row['results_sha256']=json.loads((folder/'retrieval.json').read_text(encoding='utf-8'))['sha256']
        row['diagnostics']=[]
        with zipfile.ZipFile(folder/'results.zip') as result:
            for module in spec['new_modules']:
                name='compile_'+module+'.log'
                if name in result.namelist():
                    log=result.read(name).decode()
                    row['diagnostics']+=re.findall(r'^.*?:\d+:\d+: (?:error(?:\([^)]*\))?|warning):[^\n]*',log,re.M)
    rows.append(row)
current=[row for row in rows if row['attempt']>=branch.get('current_approach_first_attempt',branch['first_source_attempt'])]
assert len(current)<=card['proof_approach_attempt_cap']
if branch.get('current_approach_first_attempt',branch['first_source_attempt'])!=branch['first_source_attempt']:
    review_path=ROOT/branch['approach_review']['path']
    review=json.loads(review_path.read_text(encoding='utf-8'))
    import hashlib
    assert hashlib.sha256(review_path.read_bytes()).hexdigest()==branch['approach_review']['sha256']
    assert review['next_approach_first_attempt']==branch['current_approach_first_attempt'] and len(review['evidence'])==6
branch['submissions']=rows
branch['current_approach_submissions']=current
observed_rows=[row for row in rows if (H/f'R11_public_component_{row["attempt"]}/observation.json').exists()]
if component in ['ram_lookup_loop','ram_lookup_factored','ram_unlink_advance','ram_unlink_controller','ram_observation','ram_frame_control','ram_producer','ram_preparation'] and observed_rows:
    latest=H/f'R11_public_component_{observed_rows[-1]["attempt"]}'
    spec=json.loads((latest/'spec.json').read_text(encoding='utf-8'))
    observed=json.loads((latest/'observation.json').read_text(encoding='utf-8'))
    progress=observed['progress'] or {}
    accepted=branch.get('status','').startswith('closed_') and branch.get('exit_check')==observed_rows[-1]['attempt']
    modules=[]
    failures=[]
    with zipfile.ZipFile(latest/'sources.zip') as source:
        for module in spec['new_modules']:
            text=source.read('source/'+module+'.lean').decode()
            headers=re.findall(r'^theorem .*?(?=\s*:=\s*by\b)',text,re.M|re.S)
            compiled=module in progress.get('compiled_modules',[])
            failed=module in (observed.get('failure') or {}).get('failures',{})
            modules.append(dict(module=module,statement_count=len(headers),source_sha256=spec['source_sha256'][module],
                compilation_status=('accepted_component_source_types_axioms_final_audit_pending' if accepted else
                    'compiled_source_only_full_target_unaccepted') if compiled else 'failed' if failed else 'pending',
                complete_candidate_headers=headers))
            if (latest/'results.zip').exists():
                with zipfile.ZipFile(latest/'results.zip') as result:
                    name='compile_'+module+'.log'
                    log=result.read(name).decode() if name in result.namelist() else ''
                declarations=list(re.finditer(r'^theorem (\w+)',text,re.M))
                for error in re.finditer(re.escape(module)+r'\.lean:(\d+):(\d+): error(?:\([^)]*\))?: ([^\n]*)',log):
                    line=int(error[1])
                    offset=sum(len(part) for part in text.splitlines(keepends=True)[:line-1])
                    preceding=[match for match in declarations if match.start()<=offset]
                    failures.append(dict(module=module,declaration=preceding[-1][1] if preceding else None,
                        line=line,diagnostic=error[3]))
    card['latest_source_check_breakdown']=dict(attempt=observed_rows[-1]['attempt'],
        stage=progress.get('stage'),modules=modules,failed_declarations=failures,
        complete_target_accepted=accepted)
card['status']='in_progress'
path.write_text(json.dumps(card,indent=2)+'\n',encoding='utf-8')
sys.argv=[str(H/'update_completion_ledger.py')]
runpy.run_path(sys.argv[0],run_name='__main__')
