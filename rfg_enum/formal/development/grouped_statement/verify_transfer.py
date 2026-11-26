"""Exact independent profile-statement comparison and protected kernel replay.

Run only in the existing capped .78 workspace with pinned dependencies.
This does not replace exact-public-commit full Palomar CI.
"""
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
limits = {key: (cgroup / key).read_text().strip()
          for key in ('memory.max', 'memory.swap.max', 'pids.max')}
assert limits['memory.max'] != 'max' and int(limits['memory.max']) <= 8 * 1024**3
assert limits['memory.swap.max'] == '0' and limits['pids.max'] != 'max' and int(limits['pids.max']) <= 64
resource.setrlimit(resource.RLIMIT_STACK, (1024**3, 1024**3))
resource.setrlimit(resource.RLIMIT_FSIZE, (256 * 1024**2, 256 * 1024**2))
build = json.loads((root / 'transfer-build-report.json').read_text())
claim = (root / 'TransferChallenge.lean').read_bytes()
assert hashlib.sha256(claim).hexdigest() == build['sha256']
assert len(claim.splitlines()) == build['lines'] <= 1000 and len(claim) == build['bytes'] <= 102400
config = json.loads((root / 'transfer-comparator.json').read_text())
assert config['challenge_module'] == 'TransferChallenge' and config['solution_module'] == 'TransferSolution'
expected_data = ['unitPoolNumericProfile', 'numericCycleAnchorSelection',
    'arithmeticPartitionNumericProfile', 'numericCycleProfileSum', 'numericCycleRemainderProfile',
    'numericCycleSelectedProfile', 'numericCycleProfileQuotient', 'numericCycleProfileRemoveUnit',
    'numericInventoryRemoveCycle', 'finListing', 'boundedDigitVectorListing',
    'numericCycleVectorArithmeticListing']
expected_names = {'ReducibleFlow.Formal.' + name for name in expected_data} | {
    'ReducibleFlow.Statement.' + name for name in ['rotationZero', 'rotationOne',
    'rotationNext', 'rotationOrigin', 'rotationStep', 'rotationReturnNext', 'rotationRegionReturn']}
assert set(config.get('definition_names', [])) == expected_names
assert set(config['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
protected = {**config, 'external_kernels': {'nanoda': [str(toolchain / 'bin/nanoda_bin')]}}
(root / 'protected-transfer-comparator.json').write_text(json.dumps(protected, indent=2) + '\n')
cli = toolchain / 'src/lean/lake/Lake/CLI/Check.lean'
cli_source = cli.read_text()
cli_sha = hashlib.sha256(cli_source.encode()).hexdigest()
assert cli_sha == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
primitives = cli_source[cli_source.index('def primitiveTargets'):cli_source.index('def builtinTargets')]
primitives = re.findall(r'``([\w.]+)', re.sub(r'--[^\n]*', '', primitives))
assert len(primitives) == 26
targets = ['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind'] + config['theorem_names'] + config['permitted_axioms'] + primitives + config['definition_names']
environment = os.environ.copy()
environment['LEAN_PATH'] = ':'.join(map(str, [root / 'package-build', root / 'mathlib-build',
    Path('/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib')]))
environment['PATH'] = str(toolchain / 'bin') + ':' + environment.get('PATH', '')
sources = ['TransferChallenge.lean', 'TransferSolution.lean', 'transfer-comparator.json',
           'ProfileModels.lean', 'ProfilePackages.lean', 'ProfileEngine.lean',
           'ProfileEngineCorrectness.lean', 'ProfileEnginePublication.lean', 'OrbitModels.lean', 'OrbitPackages.lean',
           'EndpointModels.lean', 'EndpointPackages.lean', 'TransferModels.lean', 'TransferPackages.lean']
report = dict(success=False, whole_paper_complete=False, started=time.time(), limits=limits,
    cli_source_sha256=cli_sha,
    verifier_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    protected_comparator=protected,
    nanoda_sha256=hashlib.sha256((toolchain / 'bin/nanoda_bin').read_bytes()).hexdigest(),
    sources={name: hashlib.sha256((root / name).read_bytes()).hexdigest() for name in sources}, commands=[])
commands = []
for name in ['TransferChallenge', 'TransferSolution']:
    commands.append(([str(toolchain / 'bin/lean'), '-M', '5500', '-j', '1', '-o',
                      str(root / 'package-build' / (name + '.olean')), str(root / (name + '.lean'))],
                     root / (name + '.log')))
for name in ['TransferChallenge', 'TransferSolution']:
    commands.append(([str(toolchain / 'bin/leanexport'), name, '--', *targets], root / (name + '.ndjson')))
commands.append(([str(toolchain / 'bin/lake'), 'comparator',
    '--config=' + str(root / 'protected-transfer-comparator.json'),
    '--challenge-from-export=' + str(root / 'TransferChallenge.ndjson'),
    '--solution-from-export=' + str(root / 'TransferSolution.ndjson')], root / 'transfer-comparator.log'))
try:
    for command, output in commands:
        started = time.time()
        with output.open('w') as stream, (root / 'transfer-command-stderr.log').open('w') as errors:
            done = subprocess.run(command, cwd=root, env=environment, stdout=stream,
                                  stderr=errors, timeout=240)
        report['commands'].append(dict(executable=Path(command[0]).name,
            arguments=command[1:], exit_code=done.returncode,
            seconds=time.time() - started, output_bytes=output.stat().st_size))
        if done.returncode:
            print((root / 'transfer-command-stderr.log').read_text(errors='replace')[-5000:], flush=True)
            print(output.read_text(errors='replace')[-7000:], flush=True)
            raise SystemExit(done.returncode)
    report['success'] = True
finally:
    report['finished'] = time.time()
    report['memory_peak'] = (cgroup / 'memory.peak').read_text().strip()
    (root / 'transfer_verification.json').write_text(json.dumps(report, indent=2) + '\n')
