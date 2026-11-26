"""Bounded official Comparator + Lean kernel + pinned NanoDa for the Gamma group."""
from pathlib import Path
import hashlib
import json
import os
import re
import resource
import subprocess
import time

root = Path(__file__).resolve().parent
toolchain = Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/'
                 'toolchain/lean-4.35.0-rc3-linux')
cg = next(line.split('::', 1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines()
          if line.startswith('0::'))
cgroup = Path('/sys/fs/cgroup') / cg.lstrip('/')
limits = {key: (cgroup/key).read_text().strip()
          for key in ('memory.max', 'memory.swap.max', 'pids.max')}
assert limits['memory.max'] != 'max' and int(limits['memory.max']) <= 8*1024**3
assert limits['memory.swap.max'] == '0'
assert limits['pids.max'] != 'max' and int(limits['pids.max']) <= 64
resource.setrlimit(resource.RLIMIT_STACK, (1024**3, 1024**3))
resource.setrlimit(resource.RLIMIT_FSIZE, (256*1024**2, 256*1024**2))
build = json.loads((root/'gamma-build-report.json').read_text())
claim = (root/'GammaChallenge.lean').read_bytes()
assert hashlib.sha256(claim).hexdigest() == build['sha256']
assert len(claim.splitlines()) == build['lines'] <= 1000
assert len(claim) == build['bytes'] <= 102400
assert build['unconstrained_computational_definition_holes'] == 0
config = json.loads((root/'gamma-comparator.json').read_text())
assert config['challenge_module'] == 'GammaChallenge' and config['solution_module'] == 'GammaSolution'
assert config['definition_names'] == []
assert len(config['theorem_names']) == build['theorem_targets']
assert 'ReducibleFlow.Statement.gamma_physical_package' in config['theorem_names']
assert set(config['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
nanoda = toolchain/'bin/nanoda_bin'
nanoda_sha = hashlib.sha256(nanoda.read_bytes()).hexdigest()
assert nanoda_sha == '8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
cli = toolchain/'src/lean/lake/Lake/CLI/Check.lean'
cli_sha = hashlib.sha256(cli.read_bytes()).hexdigest()
assert cli_sha == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
text = cli.read_text()
primitives = text[text.index('def primitiveTargets'):text.index('def builtinTargets')]
primitives = re.findall(r'``([\w.]+)', re.sub(r'--[^\n]*', '', primitives))
assert len(primitives) == 26
protected = {**config, 'external_kernels': {'nanoda': [str(nanoda)]}}
(root/'protected-gamma-comparator.json').write_text(json.dumps(protected, indent=2)+'\n')
targets = ['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind'] + config['theorem_names']
targets += config['permitted_axioms'] + primitives
environment = os.environ.copy()
environment['LEAN_PATH'] = ':'.join(map(str, [root/'package-build', root/'mathlib-build',
    Path('/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib')]))
environment['PATH'] = str(toolchain/'bin')+':'+environment.get('PATH', '')
modules = ['GammaForestModels', 'GammaForestPackages', 'GammaInverseModels', 'GammaInversePackages',
    'GammaPhysicalModels', 'GammaPhysicalBridges', 'GammaPhysicalPackages', 'GammaBoundaryPackages',
    'InspectGammaPhysical']
sources = [name+'.lean' for name in modules+['GammaChallenge', 'GammaSolution']]
sources += ['gamma-comparator.json', 'gamma-build-report.json']
report = dict(success=False, whole_paper_complete=False, started=time.time(), limits=limits,
    cli_source_sha256=cli_sha, nanoda_sha256=nanoda_sha, protected_comparator=protected,
    verifier_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    sources={name: hashlib.sha256((root/name).read_bytes()).hexdigest() for name in sources}, commands=[])
commands = []
for name in modules+['GammaChallenge', 'GammaSolution']:
    commands.append(([str(toolchain/'bin/lean'), '-M', '5500', '-j', '1', '-o',
        str(root/'package-build'/(name+'.olean')), str(root/(name+'.lean'))], root/(name+'.log')))
for name in ['GammaChallenge', 'GammaSolution']:
    commands.append(([str(toolchain/'bin/leanexport'), name, '--', *targets], root/(name+'.ndjson')))
commands.append(([str(toolchain/'bin/lake'), 'comparator',
    '--config='+str(root/'protected-gamma-comparator.json'),
    '--challenge-from-export='+str(root/'GammaChallenge.ndjson'),
    '--solution-from-export='+str(root/'GammaSolution.ndjson')], root/'gamma-comparator.log'))
try:
    for command, output in commands:
        started = time.time()
        with output.open('w') as stream, (root/'gamma-stderr.log').open('w') as errors:
            done = subprocess.run(command, cwd=root, env=environment, stdout=stream,
                stderr=errors, timeout=240)
        report['commands'].append(dict(executable=Path(command[0]).name, arguments=command[1:],
            exit_code=done.returncode, seconds=time.time()-started, output_bytes=output.stat().st_size))
        print(Path(command[0]).name, done.returncode, flush=True)
        if done.returncode:
            print((root/'gamma-stderr.log').read_text(errors='replace')[-3000:], flush=True)
            print(output.read_text(errors='replace')[-7000:], flush=True)
            raise SystemExit(done.returncode)
    report['success'] = True
finally:
    report['finished'] = time.time()
    report['memory_peak'] = (cgroup/'memory.peak').read_text().strip()
    (root/'gamma_comparison.json').write_text(json.dumps(report, indent=2)+'\n')
