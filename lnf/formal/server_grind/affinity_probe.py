import json, os
from pathlib import Path
job = Path('/home/morse/codex-lnf-formal-20261006-source-repair-trace')
state = json.loads((job/'control/status.json').read_text())
pid = state['pid']
cpus = set(sorted(os.sched_getaffinity(pid))[:4])
os.sched_setaffinity(pid, cpus)
assert os.sched_getaffinity(pid) == cpus
group = Path('/sys/fs/cgroup/user.slice/user-1005.slice/user@1005.service/app.slice/lnf-grind-20261006.scope')
rows = []
for proc in (group/'cgroup.procs').read_text().split():
    try:
        status = dict(line.split(':',1) for line in Path('/proc',proc,'status').read_text().splitlines() if ':' in line)
        rows.append({'pid':proc, 'name':status['Name'].strip(), 'threads':status['Threads'].strip(), 'rss':status.get('VmRSS','').strip()})
    except FileNotFoundError: pass
print(json.dumps({'controller_affinity':sorted(cpus), 'pids_current':(group/'pids.current').read_text().strip(), 'pids_events':(group/'pids.events').read_text().strip(), 'processes':rows}, indent=2))
