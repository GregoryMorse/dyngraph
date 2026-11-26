"""Incremental official comparison of named referee-revision claims.

This is NOT a clean build, a replacement data-port audit, a faithfulness
certificate or release clearance. It records precisely the official
Comparator/default-kernel/NanoDa check of the current candidate exports.
Original release evidence and proof sources are never overwritten.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import resource
import subprocess
import time

ROOT = Path(__file__).resolve().parent
BASE = Path('/home/morse/dyngraph-enum-compact-20261103-01')
TOOL = Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/toolchain/lean-4.35.0-rc3-linux')
S, F = 'ReducibleFlow.Statement.', 'ReducibleFlow.Formal.'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('subject', choices=['Rooted', 'Arithmetic'])
    args = parser.parse_args()
    subject = args.subject
    prefix = 'named-'+subject.lower()
    challenge, solution = ['Referee'+subject+role for role in ('Challenge', 'Solution')]
    claim = ROOT/(challenge+'.lean')
    source = claim.read_text()
    assert len(source.splitlines()) <= 1000 and claim.stat().st_size <= 102400
    assert all(token not in source for token in
        ('run_elab', 'import all Lean.Meta', '._proof_'))
    assert not re.search(r'attribute \[local instance \d+', source)
    theorem_names = [S+name for name in re.findall(r'(?m)^theorem (\w+)', source)
        if name.startswith('rooted_') or name.startswith('publication_') or
        name in ('arithmetic_data_unique', 'arithmetic_carrier_package')]
    assert len(theorem_names) == (5 if subject == 'Rooted' else 36)
    definitions = [] if subject == 'Rooted' else [S+'arithmeticData'] + [F+name for name in
        ('finListing', 'permutationOrbitSetoid', 'sigmaListing', 'sccSetoid', 'graphFamilyPlainSetoid')]
    cg = next(line.split('::', 1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines()
        if line.startswith('0::'))
    group = Path('/sys/fs/cgroup')/cg.lstrip('/')
    limits = {key:(group/key).read_text().strip() for key in ('memory.max','memory.swap.max','pids.max')}
    assert 0 < int(limits['memory.max']) <= 8*1024**3 and limits['memory.swap.max'] == '0'
    assert 0 < int(limits['pids.max']) <= 64
    resource.setrlimit(resource.RLIMIT_STACK, (1024**3,1024**3))
    resource.setrlimit(resource.RLIMIT_FSIZE, (512*1024**2,512*1024**2))
    cli = TOOL/'src/lean/lake/Lake/CLI/Check.lean'
    nanoda = TOOL/'bin/nanoda_bin'
    assert sha(cli) == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
    assert sha(nanoda) == '8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
    text = cli.read_text()
    primitives = re.findall(r'``([\w.]+)', re.sub(r'--[^\n]*','',
        text[text.index('def primitiveTargets'):text.index('def builtinTargets')]))
    assert len(primitives) == 26
    config = dict(challenge_module=challenge, solution_module=solution,
        theorem_names=theorem_names, definition_names=definitions,
        permitted_axioms=['propext','Quot.sound','Classical.choice'],
        external_kernels={'nanoda':[str(nanoda)]})
    config_path = ROOT/(prefix+'-comparator.json')
    config_path.write_text(json.dumps(config,indent=2)+'\n')
    env = dict(os.environ)
    env['PATH'] = str(TOOL/'bin')+':'+env.get('PATH','')
    env['LEAN_PATH'] = ':'.join(map(str,[ROOT/'diagnostic-lib', BASE/'package-build',
        BASE/'mathlib-build', Path('/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib')]))
    report = dict(success=False, incremental_comparison_only=True, clean_build=False,
        registry_ready=False, data_port_audit_refreshed=False, limits=limits,
        sources={module:sha(ROOT/(module+'.lean')) for module in (challenge,solution)},
        verifier_sha256=sha(Path(__file__)), cli_sha256=sha(cli), nanoda_sha256=sha(nanoda),
        comparator_config=config, commands=[], started=time.time())
    targets = ['Quot','Quot.mk','Quot.lift','Quot.ind']+theorem_names+definitions+config['permitted_axioms']+primitives
    commands = [([str(TOOL/'bin/lean'),'-M','6000','-j','1','-o',
        str(ROOT/'diagnostic-lib'/(module+'.olean')),str(ROOT/(module+'.lean'))],
        ROOT/(prefix+'-'+module+'.log')) for module in (challenge,solution)]
    exports = [ROOT/(prefix+'-'+module+'.ndjson') for module in (challenge,solution)]
    commands += [([str(TOOL/'bin/leanexport'),module,'--',*targets], output)
        for module,output in zip((challenge,solution),exports)]
    commands.append(([str(TOOL/'bin/lake'),'comparator','--config='+str(config_path),
        '--challenge-from-export='+str(exports[0]),
        '--solution-from-export='+str(exports[1])],ROOT/(prefix+'-comparator.log')))
    try:
        for command, output in commands:
            start = time.monotonic()
            with output.open('w') as stream:
                result = subprocess.run(command,cwd=ROOT,env=env,stdout=stream,stderr=subprocess.PIPE,
                    text=True,timeout=240)
            row = dict(executable=Path(command[0]).name, exit_code=result.returncode,
                seconds=round(time.monotonic()-start,2),output_bytes=output.stat().st_size,
                stderr_tail=result.stderr[-4000:])
            if command[0].endswith('/lake') or result.returncode:
                row['output_tail'] = output.read_text(errors='replace')[-12000:]
            report['commands'].append(row)
            print(row['executable'],row['exit_code'],flush=True)
            assert result.returncode == 0, row
        report['success'] = True
    finally:
        report['finished'] = time.time()
        report['memory_peak_bytes'] = int((group/'memory.peak').read_text())
        (ROOT/(prefix+'-comparison.json')).write_text(json.dumps(report,indent=2)+'\n')


if __name__ == '__main__':
    main()
