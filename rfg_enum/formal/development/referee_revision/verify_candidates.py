"""One-compiler, hard-capped diagnostic; not official or clean-build evidence."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import resource
import subprocess
import time

ROOT = Path(__file__).resolve().parent
BASE = Path('/home/morse/dyngraph-enum-compact-20261103-01')
TOOL = Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/toolchain/lean-4.35.0-rc3-linux')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('modules', nargs='*')
    parser.add_argument('--report', default='CANDIDATE_COMPILER_REPORT.json')
    args = parser.parse_args()
    modules = args.modules or ['Referee'+subject+role for subject in ('Rooted','Arithmetic','Structure') for role in ('Challenge','Solution')]
    assert all(module in {'Referee'+subject+role for subject in ('Rooted','Arithmetic','Structure') for role in ('Challenge','Solution')} for module in modules)
    report_path = ROOT/args.report
    assert report_path.parent == ROOT and report_path.suffix == '.json'
    group = next(line.split('::', 1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
    cg = Path('/sys/fs/cgroup')/group.lstrip('/')
    limits = {name:(cg/name).read_text().strip() for name in ('memory.max','memory.swap.max','pids.max')}
    assert 0 < int(limits['memory.max']) <= 8*1024**3 and limits['memory.swap.max'] == '0'
    assert 0 < int(limits['pids.max']) <= 64
    resource.setrlimit(resource.RLIMIT_STACK, (1024**3,1024**3))
    resource.setrlimit(resource.RLIMIT_FSIZE, (128*1024**2,128*1024**2))
    output = ROOT/'diagnostic-lib'
    output.mkdir(exist_ok=True)
    env = dict(os.environ)
    env['LEAN_PATH'] = ':'.join(map(str,[output,BASE/'package-build',BASE/'mathlib-build',
        Path('/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib')]))
    version = subprocess.check_output([str(TOOL/'bin/lean'),'--version'],text=True)
    assert '4.35.0-rc3' in version and '470d5ce1400764999581fd26d5d72b00d990b0f4' in version
    report = dict(success=False, diagnostic_only=True, clean_build=False,
        official_Comparator_or_NanoDa_pass=False, limits=limits, compiler=version.strip(), commands=[], started=time.time())
    try:
        for module in modules:
                role = 'Solution' if module.endswith('Solution') else 'Challenge'
                source = ROOT/(module+'.lean')
                if role == 'Solution':
                    assert 'sorry' not in source.read_text() and 'native_decide' not in source.read_text()
                command = [str(TOOL/'bin/lean'),'-M','6000','-j','1','-o',str(output/(module+'.olean')),str(source)]
                start = time.monotonic()
                result = subprocess.run(command,cwd=ROOT,env=env,stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,text=True,timeout=180)
                row = dict(module=module,exit_code=result.returncode,seconds=round(time.monotonic()-start,2),
                    source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),output=result.stdout[-20000:])
                row['admission_free_solution'] = role != 'Solution' or ('sorryAx' not in result.stdout and result.returncode == 0)
                report['commands'].append(row)
                report_path.write_text(json.dumps(report,indent=2)+'\n')
                print(module+': '+str(result.returncode),flush=True)
        report['success'] = all(row['exit_code']==0 and row['admission_free_solution'] for row in report['commands'])
    finally:
        report['finished'] = time.time()
        report_path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2),flush=True)


if __name__ == '__main__':
    main()
