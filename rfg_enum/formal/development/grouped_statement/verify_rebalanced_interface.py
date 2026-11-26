"""Pinned official verification for the three rebalanced enum interfaces.

The strict source-module audit and typed native data-port audit are both
mandatory. All mathematical data bindings are enumerated below. Comparator,
Lean, NanoDa, their exports, and the permitted axioms are unchanged. This is
an incremental source-bound check, not a substitute for clean release CI.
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
from specified_port_dependencies import audit_port_dependencies, CURRENT_PORTS

ROOT = Path(__file__).resolve().parent
S, F = 'ReducibleFlow.Statement.', 'ReducibleFlow.Formal.'
PORTS = CURRENT_PORTS
PERMITTED = {'propext', 'Classical.choice', 'Quot.sound'}
TOOLCHAIN = Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/'
                 'toolchain/lean-4.35.0-rc3-linux')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plan', type=Path, required=True)
    args = parser.parse_args()
    path = args.plan.resolve()
    assert path.parent == ROOT
    plan = read(path)
    assert plan['verification_runner'] == Path(__file__).name
    subject, prefix = plan['subject'], plan['prefix']
    assert subject in PORTS and re.fullmatch('[a-z][a-z0-9-]+', prefix)
    config_path = ROOT / (prefix + '-comparator.json')
    build_path = ROOT / (prefix + '-build-report.json')
    config, build = read(config_path), read(build_path)
    challenge, solution = config['challenge_module'], config['solution_module']
    assert set(config['definition_names']) == PORTS[subject]
    assert set(config['permitted_axioms']) == PERMITTED
    claim = ROOT / (challenge + '.lean')
    assert sha(claim) == build['sha256']
    assert len(claim.read_bytes().splitlines()) == build['lines'] <= 1000
    assert claim.stat().st_size == build['bytes'] <= 102400
    data = read(ROOT / ('rebalanced_' + subject + '_data.json'))
    assert data['module'] == challenge and data['no_unregistered_computational_holes'] is True
    holes = set(data['registered_complete_value_holes'])
    concrete = set(data.get('registered_concrete_records', []))
    assert holes | concrete == PORTS[subject] and not holes & concrete
    role_path = ROOT / plan['role_map']
    roles = read(role_path)
    assert roles['authorization'] == '2026-11-07: Yes—retain all generated propositions in verified support'
    assert roles['data_audit_sha256'] == sha(ROOT / ('rebalanced_' + subject + '_data.json'))
    selected, supporting = set(roles['registry_targets']), set(roles['supporting_propositions'])
    assert not selected & supporting
    assert selected | supporting == set(roles['all_propositions']) == set(data['propositions'])
    assert set(config['theorem_names']) == selected == set(build['named_proposition_targets'])
    required_principal = {
        'rooted': {S + 'rooted_enumeration_package', S + 'rooted_normal_form_package'},
        'structure': {S + name for name in ('publication_structure_package', 'structural_data_package',
            'selfcore_family_package', 'flat_strong_family_package')},
        'arithmetic': {S + 'arithmetic_carrier_package'},  # counting assertions are in the complete unique record type
    }
    assert required_principal[subject] <= selected
    generated_path = ROOT / plan['generated_support_report']
    generated = read(generated_path)
    generated_subject = generated['subjects'][subject]
    assert {row['source'] for row in generated_subject['mappings']} == set(data['propositions'])
    assert generated_subject['data_inventory'] == data
    assert generated['native_audit']['permitted_axioms_only'] is True
    assert all(set(row['axioms']) <= PERMITTED for row in generated['native_audit']['root_axioms'])
    native_types = read(ROOT / ('rebalanced_' + subject + '_native_types.json'))
    challenge_types = read(ROOT / ('rebalanced_' + subject + '_challenge_types.json'))
    first = {row['name']: row for row in native_types['declarations']}
    second = {row['name']: row for row in challenge_types['declarations']}
    assert first.keys() == second.keys()
    for name in first:
        for key in ('canonical_type', 'universe_parameters'):
            assert first[name][key] == second[name][key], (name, key)
    if subject == 'rooted':
        native = read(ROOT / 'rebalanced_rooted_native_axioms.json')
        binding_report = None
        support = [S + 'rooted_normal_form_package']
    else:
        binding_report = read(ROOT / plan['binding_report'])
        bindings = binding_report['bindings']
        assert {row['implementation'] for row in bindings} == PORTS[subject]
        assert len(bindings) == len(PORTS[subject])
        for row in bindings:
            assert row['typed_satisfaction_and_uniqueness_checked'] is True
            closure = row['specification_closure']
            assert closure['permitted_axioms_only'] is True
            assert all(set(r['axioms']) <= PERMITTED for r in closure['root_axioms'])
        native = binding_report['native_audit']
        support = [row[key] for row in bindings for key in ('satisfaction', 'uniqueness')]
        support += plan.get('support_roots', [])
    dependency_audit = audit_port_dependencies(subject, data, binding_report['bindings'] if binding_report else [])
    support = sorted(set(support) | set(generated_subject['native_export_roots']))
    assert native['permitted_axioms_only'] is True
    assert all(set(row['axioms']) <= PERMITTED for row in native['root_axioms'])
    cg = next(line.split('::', 1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines()
              if line.startswith('0::'))
    cgroup = Path('/sys/fs/cgroup') / cg.lstrip('/')
    limits = {key: (cgroup / key).read_text().strip() for key in
              ('memory.max', 'memory.swap.max', 'pids.max')}
    assert limits['memory.max'] != 'max' and 0 < int(limits['memory.max']) <= 8 * 1024**3
    assert limits['memory.swap.max'] == '0'
    assert limits['pids.max'] != 'max' and 0 < int(limits['pids.max']) <= 64
    resource.setrlimit(resource.RLIMIT_STACK, (1024**3, 1024**3))
    resource.setrlimit(resource.RLIMIT_FSIZE, (512 * 1024**2, 512 * 1024**2))
    cli, nanoda = TOOLCHAIN / 'src/lean/lake/Lake/CLI/Check.lean', TOOLCHAIN / 'bin/nanoda_bin'
    assert sha(cli) == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
    assert sha(nanoda) == '8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
    cli_text = cli.read_text()
    primitives = re.findall(r'``([\w.]+)', re.sub(r'--[^\n]*', '',
        cli_text[cli_text.index('def primitiveTargets'):cli_text.index('def builtinTargets')]))
    assert len(primitives) == 26
    protected = dict(config, external_kernels={'nanoda': [str(nanoda)]})
    protected_path = ROOT / ('protected-' + prefix + '-comparator.json')
    protected_path.write_text(json.dumps(protected, indent=2) + '\n')
    targets = ['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind'] + config['theorem_names']
    targets += config['definition_names'] + config['permitted_axioms'] + primitives
    environment = dict(os.environ)
    environment['PATH'] = str(TOOLCHAIN / 'bin') + ':' + environment.get('PATH', '')
    environment['LEAN_PATH'] = ':'.join(map(str, [ROOT / 'package-build', ROOT / 'mathlib-build',
        Path('/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib')]))
    sources = set(plan['source_modules']) | {challenge, solution}
    assert set(plan['compile_modules']) <= sources
    assert all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", name) for name in sources)
    controls = [path, config_path, build_path, role_path, generated_path, ROOT / 'specified_port_dependencies.py'] + [ROOT / ('rebalanced_' + subject + suffix)
        for suffix in ('_data.json', '_native_types.json', '_challenge_types.json')]
    controls.append(ROOT / ('rebalanced_rooted_native_axioms.json' if subject == 'rooted'
                            else plan['binding_report']))
    report = dict(success=False, whole_paper_complete=False, clean_release_build=False,
        prefix=prefix, started=time.time(), limits=limits, export_file_cap_bytes=512 * 1024**2,
        verifier_sha256=sha(Path(__file__)), cli_source_sha256=sha(cli), nanoda_sha256=sha(nanoda),
        sources={name: sha(ROOT / (name + '.lean')) for name in sources},
        control_hashes={name.name: sha(name) for name in controls},
        exact_type_matches=len(first), explicit_total_data_ports=sorted(PORTS[subject]),
        protected_comparator=protected, extra_solution_support_roots=support,
        specified_port_dependency_audit=dependency_audit, commands=[])
    commands = []
    for module in plan['compile_modules']:
        commands.append(([str(TOOLCHAIN / 'bin/lean'), '-M', '5500', '-j', '1', '-o',
            str(ROOT / 'package-build' / (module + '.olean')), str(ROOT / (module + '.lean'))],
            ROOT / (prefix + '-' + module + '.log')))
    for module in (challenge, solution):
        export_targets = targets + (support if module == solution else [])
        commands.append(([str(TOOLCHAIN / 'bin/leanexport'), module, '--', *export_targets],
                         ROOT / (module + '.ndjson')))
    commands.append(([str(TOOLCHAIN / 'bin/lake'), 'comparator', '--config=' + str(protected_path),
        '--challenge-from-export=' + str(ROOT / (challenge + '.ndjson')),
        '--solution-from-export=' + str(ROOT / (solution + '.ndjson'))],
        ROOT / (prefix + '-comparator.log')))
    try:
        for command, output in commands:
            started = time.time()
            with output.open('w') as stream, (ROOT / (prefix + '-stderr.log')).open('w') as errors:
                done = subprocess.run(command, cwd=ROOT, env=environment, stdout=stream,
                                      stderr=errors, timeout=240)
            report['commands'].append(dict(executable=Path(command[0]).name, arguments=command[1:],
                exit_code=done.returncode, seconds=time.time() - started, output_bytes=output.stat().st_size))
            print(Path(command[0]).name, done.returncode, flush=True)
            if done.returncode:
                print((ROOT / (prefix + '-stderr.log')).read_text(errors='replace')[-3000:], flush=True)
                print(output.read_text(errors='replace')[-7000:], flush=True)
                raise SystemExit(done.returncode)
        report['success'] = True
    finally:
        report['finished'] = time.time()
        report['memory_peak'] = (cgroup / 'memory.peak').read_text().strip()
        (ROOT / (prefix + '-comparison.json')).write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
