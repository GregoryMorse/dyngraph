"""Serial capped verification of a source-bound independent-interface plan.

The official checker and kernels are pinned, never modified. A plan lists
changed modules to compile and all proof-source modules to bind. Previously
verified dependencies may be reused; full clean release verification remains
a distinct final gate.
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

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--plan', type=Path, required=True)
args = parser.parse_args()
root = Path(__file__).resolve().parent
plan_path = args.plan.resolve()
assert plan_path.parent == root
plan = json.loads(plan_path.read_text())
prefix = plan['prefix']
assert re.fullmatch('[a-z][a-z0-9-]+', prefix)
toolchain = Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/'
                 'toolchain/lean-4.35.0-rc3-linux')
cg = next(line.split('::', 1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines()
          if line.startswith('0::'))
cgroup = Path('/sys/fs/cgroup')/cg.lstrip('/')
limits = {key: (cgroup/key).read_text().strip() for key in ('memory.max', 'memory.swap.max', 'pids.max')}
assert limits['memory.max'] != 'max' and 0 < int(limits['memory.max']) <= 8*1024**3
assert limits['memory.swap.max'] == '0'
assert limits['pids.max'] != 'max' and 0 < int(limits['pids.max']) <= 64
resource.setrlimit(resource.RLIMIT_STACK, (1024**3, 1024**3))
resource.setrlimit(resource.RLIMIT_FSIZE, (256*1024**2, 256*1024**2))
config_path = root/(prefix+'-comparator.json')
build_path = root/(prefix+'-build-report.json')
config = json.loads(config_path.read_text())
build = json.loads(build_path.read_text())
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
challenge, solution = config['challenge_module'], config['solution_module']
for module in [challenge, solution]+plan['compile_modules']+plan['source_modules']:
    assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", module), module
claim = root/(challenge+'.lean')
assert build['sha256'] == sha(claim)
assert build['lines'] == len(claim.read_bytes().splitlines()) <= 1000
assert build['bytes'] == claim.stat().st_size <= 102400
assert build['unconstrained_computational_definition_holes'] == 0
# Pure graph-coordinate constructors are compared as named definitions,
# with exhaustive universal equations selected as theorem targets. Their
# Challenge bodies remain concrete; no evaluator/count oracle is permitted.
contracts = plan['constructor_contracts']
assert contracts and set(config['definition_names']) == set(contracts)
assert len(config['definition_names']) == len(contracts)
for name, constraints in contracts.items():
    assert name in build['declarations']
    assert constraints and len(constraints) == len(set(constraints))
    assert set(constraints) <= set(config['theorem_names'])
assert set(config['theorem_names']) == set(build['named_proposition_targets']) | set(build['proposition_only_compiler_auxiliaries'])
assert len(config['theorem_names']) == build['theorem_targets']
assert set(config['permitted_axioms']) == {'propext', 'Quot.sound', 'Classical.choice'}
assert set(plan['compile_modules']) <= set(plan['source_modules'])
nanoda = toolchain/'bin/nanoda_bin'
nanoda_sha = sha(nanoda)
assert nanoda_sha == '8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
cli = toolchain/'src/lean/lake/Lake/CLI/Check.lean'
cli_sha = sha(cli)
assert cli_sha == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
text = cli.read_text()
primitives = re.findall(r'``([\w.]+)', re.sub(r'--[^\n]*', '',
    text[text.index('def primitiveTargets'):text.index('def builtinTargets')]))
assert len(primitives) == 26
protected = {**config, 'external_kernels': {'nanoda': [str(nanoda)]}}
protected_path = root/('protected-'+prefix+'-comparator.json')
protected_path.write_text(json.dumps(protected, indent=2)+'\n')
targets = ['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind']+config['theorem_names']+config['permitted_axioms']+primitives
environment = os.environ.copy()
environment['LEAN_PATH'] = ':'.join(map(str, [root/'package-build', root/'mathlib-build',
    Path('/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib')]))
environment['PATH'] = str(toolchain/'bin')+':'+environment.get('PATH', '')
sources = [module+'.lean' for module in plan['source_modules']+[challenge, solution]]
sources += [config_path.name, build_path.name, plan_path.name]
report = dict(success=False, whole_paper_complete=False, clean_release_build=False,
    started=time.time(), limits=limits, cli_source_sha256=cli_sha, nanoda_sha256=nanoda_sha,
    verifier_sha256=sha(Path(__file__)), protected_comparator=protected, plan=plan,
    sources={name: sha(root/name) for name in sources}, commands=[])
commands = []
for module in plan['compile_modules']+[challenge, solution]:
    commands.append(([str(toolchain/'bin/lean'), '-M', '5500', '-j', '1', '-o',
        str(root/'package-build'/(module+'.olean')), str(root/(module+'.lean'))], root/(prefix+'-'+module+'.log')))
for module in [challenge, solution]:
    commands.append(([str(toolchain/'bin/leanexport'), module, '--', *targets], root/(module+'.ndjson')))
commands.append(([str(toolchain/'bin/lake'), 'comparator', '--config='+str(protected_path),
    '--challenge-from-export='+str(root/(challenge+'.ndjson')),
    '--solution-from-export='+str(root/(solution+'.ndjson'))], root/(prefix+'-comparator.log')))
try:
    for command, output in commands:
        started = time.time()
        with output.open('w') as stream, (root/(prefix+'-stderr.log')).open('w') as errors:
            done = subprocess.run(command, cwd=root, env=environment, stdout=stream, stderr=errors, timeout=240)
        report['commands'].append(dict(executable=Path(command[0]).name, arguments=command[1:],
            exit_code=done.returncode, seconds=time.time()-started, output_bytes=output.stat().st_size))
        print(Path(command[0]).name, done.returncode, flush=True)
        if done.returncode:
            print((root/(prefix+'-stderr.log')).read_text(errors='replace')[-3000:], flush=True)
            print(output.read_text(errors='replace')[-7000:], flush=True)
            raise SystemExit(done.returncode)
    report['success'] = True
finally:
    report['finished'] = time.time()
    report['memory_peak'] = (cgroup/'memory.peak').read_text().strip()
    (root/(prefix+'-comparison.json')).write_text(json.dumps(report, indent=2)+'\n')
