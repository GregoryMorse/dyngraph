import json, os
from pathlib import Path
job=Path('/home/morse/codex-lnf-formal-20261006-source-repair-trace')
state=json.loads((job/'control/status.json').read_text())
controller=state['pid']
group=Path('/sys/fs/cgroup/user.slice/user-1005.slice/user@1005.service/app.slice/lnf-grind-20261006.scope')
found=[]
for pid in (group/'cgroup.procs').read_text().split():
    if Path('/proc',pid,'comm').read_text().strip() != 'codex': continue
    for fd in Path('/proc',pid,'fd').iterdir():
        try: target=os.readlink(fd)
        except FileNotFoundError: continue
        if '/.codex/sessions/' not in target or not target.endswith('.jsonl'): continue
        path=Path(target)
        with path.open() as file: record=json.loads(file.readline(65536))
        payload=record.get('payload',{})
        if record.get('type')=='session_meta' and payload.get('cwd')==str(job/'repo'):
            value={'session_id':payload['id'], 'cwd':payload['cwd'], 'source':'current LNF Codex process rollout handle'}
            (job/'control/session.json').write_text(json.dumps(value,indent=2)+'\n')
            found.append(value)
print(json.dumps({'recorded_lnf_sessions':found}))
