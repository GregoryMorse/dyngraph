"""Strict, source-bound referee interface checks on the isolated .111 build.

Uses the unchanged pinned Lean/Lake Comparator/NanoDa and existing inspectors.
This runner never dispatches CI, submits a registry entry, or changes a proof.
Run sequentially after the fresh native build, inside an <=8 GiB cgroup.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parent
PERMITTED = {'propext', 'Quot.sound', 'Classical.choice'}
S, F = 'ReducibleFlow.Statement.', 'ReducibleFlow.Formal.'


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def partition(data, config):
    all_props = data['propositions']
    require(len(all_props) == len(set(all_props)), 'Duplicate proposition inventory')
    selected = set(config['theorem_names'])
    require(len(selected) == len(config['theorem_names']), 'Duplicate registry target')
    require(selected <= set(all_props), 'Target absent from full source audit')
    return dict(registry_targets=sorted(selected),
        supporting_proof_definition_targets=sorted(set(config.get('definition_names',[])) & set(all_props)),
        supporting_propositions=sorted(set(all_props) - selected),
        all_propositions=sorted(all_props))


def same_types(first, second):
    a = {row['name']: row for row in first['declarations']}
    b = {row['name']: row for row in second['declarations']}
    require(len(a) == len(first['declarations']) and len(b) == len(second['declarations']), 'Duplicate type')
    require(a.keys() == b.keys(), 'Unequal type inventory')
    for name in a:
        for key in ('canonical_type', 'universe_parameters'):
            require(a[name][key] == b[name][key], 'Type mismatch: ' + name + ' ' + key)
    return len(a)


def certified_types(subject, first, second, certificates=None):
    """Keep literal receipts; nonliteral types need explicit kernel proofs."""
    if subject != 'Arithmetic':
        count = same_types(first, second)
        return dict(exact_type_matches=count,literal_type_matches=count,
            kernel_type_equality_certificates=0,raw_type_mismatches=[])
    a = {row['name']:row for row in first['declarations']}
    b = {row['name']:row for row in second['declarations']}
    require(a.keys()==b.keys() and len(a)==len(first['declarations'])==len(second['declarations']),
            'Unequal or duplicate type inventory')
    require(all(a[name]['universe_parameters']==b[name]['universe_parameters'] for name in a),
            'Different universe parameters')
    require(certificates is not None and certificates['all_types_kernel_checked'] is True,
            'Kernel type-equality proofs are required')
    require(certificates['source_module']=='RefereeArithmeticChallenge' and
            certificates['native_module']=='RefereeArithmeticSolution' and
            certificates['raw_type_receipts_retained'] is True,'Wrong type-certificate domains')
    rows=certificates['certificates']
    require(len(rows)==len(a) and {row['name'] for row in rows}==set(a), 'Incomplete kernel type certificate set')
    require(len({row['certificate'] for row in rows})==len(rows) and
            all(set(row['axioms'])<=PERMITTED for row in rows), 'Invalid type-equality proof')
    mismatches=sorted(name for name in a if a[name]['canonical_type']!=b[name]['canonical_type'])
    return dict(exact_type_matches=len(a),literal_type_matches=len(a)-len(mismatches),
        kernel_type_equality_certificates=len(rows),raw_type_mismatches=mismatches)


def axiom_check(audit):
    require(audit['permitted_axioms_only'] is True, 'Native axiom audit failed')
    require(all(set(row['axioms']) <= PERMITTED for row in audit['root_axioms']), 'Prohibited axiom')


def bound_targets(entry):
    return entry.get('named_bound_theorem_targets', entry['generated_supporting_theorem_targets'])


def checked_helper_targets(subject, entry, config, audit=None):
    """Author-approved support only: actual theorems with exactly equal types."""
    helpers = bound_targets(entry)
    if 'named_bound_theorem_targets' in entry:
        actual = {name for name in config['theorem_names'] if name.startswith((
            S + 'arithmetic_source_tuple_index_', S + 'arithmetic_census_',
        ))}
        require(not any('._proof_' in name for name in config['theorem_names']),
                'Rendered targets may not be generated proof names')
    else:
        actual = {name for name in config['theorem_names'] if '._proof_' in name}
    require(len(helpers)==len(set(helpers)) and actual==set(helpers),
            'Unregistered or duplicate bound helper target')
    require(not set(helpers)&set(entry['principal_targets']), 'Bound helper listed as a principal claim')
    require(set(helpers)<=set(entry['supporting_theorem_targets']) and
            all(not name.startswith('_private.') for name in helpers), 'Invalid supporting helper role')
    if not helpers:
        return []
    require(subject=='Arithmetic' and audit is not None and audit['all_helpers_checked'] is True,
            'Missing strict bound-helper audit')
    require(audit['source_module']==config['challenge_module'] and
            audit['native_context']==entry['generated_helper_audit_module'] and
            audit['native_model_body_import']=='PublicationArithmeticModels', 'Wrong helper audit domains')
    rows=audit['helpers']
    require(len(rows)==len(helpers) and {row['name'] for row in rows}==set(helpers),
            'Incomplete or duplicate bound-helper audit')
    if 'named_bound_theorem_targets' in entry:
        require(all(row.get('source_declaration_range') is True for row in rows),
                'Named helper has no compiler-backed declaration range')
    require(all(row['source_kind']==row['native_kind']=='theorem' and
                row['exact_type_equal'] is True and row['universe_parameters_equal'] is True and
                set(row['native_axioms'])<=PERMITTED for row in rows),
            'Bound helper kind/type/universe/axiom failure')
    return sorted(helpers)


def port_dag(subject, data, bindings, plan):
    expected = set(plan['ports'][subject])
    concrete = set(data.get('registered_concrete_records', []))
    holes = set(data['registered_complete_value_holes'])
    require(data['no_unregistered_computational_holes'] is True, 'Unregistered computational hole')
    require(not concrete & holes and concrete | holes == expected, 'Source/binding port mismatch')
    require(concrete == set(plan['concrete_ports'][subject]), 'Concrete computation classification changed')
    require({row['implementation'] for row in bindings} == expected and len(bindings) == len(expected),
            'Missing, duplicate or unexpected specification')
    edges = {}
    for row in bindings:
        require(row['typed_satisfaction_and_uniqueness_checked'] is True, 'Incomplete typed binding')
        closure = row['specification_closure']
        axiom_check(closure)
        edges[row['implementation']] = sorted(expected & {item['name'] for item in closure['declarations']})
    intended = {name: [] for name in expected}
    if subject == 'Arithmetic':
        # The complete some/every predicate is defined using source SCCs.
        # Its mode-selector contract therefore depends on the SCC setoid;
        # it is not an independent carrier leaf.
        intended[F + 'ElectionModeValid'] = [F + 'sccSetoid']
        intended[S + 'arithmeticData'] = sorted(expected - {S + 'arithmeticData'})
    require(edges == intended, 'Changed specified-value dependency shape')
    pending, order = set(edges), []
    while pending:
        ready = sorted(name for name in pending if not pending & set(edges[name]))
        require(bool(ready), 'Self-dependent or cyclic specification')
        order += ready
        pending.difference_update(ready)
    return dict(edges=edges, dependency_first_order=order, cycles_rejected=True,
        exact_registration_checked=True, typed_satisfaction_and_uniqueness_checked=True)


def main():
    import resource
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workspace', type=Path, required=True)
    parser.add_argument('--reuse-native-audits',type=Path,
        help='Reuse only unchanged native scope/port audit rows from a preserved partial receipt')
    parser.add_argument('--probe-module',choices=['InspectRefereeArithmeticKernelTypes',
        'InspectRefereeDefinitionDiagnostic',
        'ArithmeticTypePair',
        'RefereePublicationScope','InspectRefereeStructurePorts','InspectRefereeArithmeticPorts',
        'InspectRefereeGeneratedSupport','KernelTypeEqualityMustFail'])
    parser.add_argument('--probe-subject',choices=['Rooted','Structure','Arithmetic'],
        help='Short official-comparison diagnostic only; never release verification')
    args = parser.parse_args()
    workspace = args.workspace.resolve()
    tool = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0-rc3'
    bootstrap = read(workspace / 'BOOTSTRAP_REPORT.json')
    fresh = read(workspace / 'FRESH_LAKE_BUILD_REPORT.json')
    require(fresh['success'] is True and fresh['completed'] == fresh['total_modules'], 'Fresh build incomplete')
    project = Path(bootstrap['project'])
    require(sha(project / 'lakefile.toml') == fresh['public_Lake_config_sha256'], 'Changed build config')
    require(sha(project / 'lake-manifest.json') == fresh['public_lock_sha256'], 'Changed lock')
    cg = next(line.split('::', 1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines()
              if line.startswith('0::'))
    group = Path('/sys/fs/cgroup') / cg.lstrip('/')
    limits = {key: (group / key).read_text().strip() for key in ('memory.max', 'memory.swap.max', 'pids.max')}
    require(0 < int(limits['memory.max']) <= 8 * 1024**3 and limits['memory.swap.max'] == '0', 'Unsafe RAM/swap cap')
    require(0 < int(limits['pids.max']) <= 64, 'Unsafe task cap')
    resource.setrlimit(resource.RLIMIT_STACK, (1024**3, 1024**3))
    # Complete supporting-proof exports are larger than focused interfaces.
    # This disk-file ceiling does not raise the independently enforced 8-GiB
    # aggregate cgroup memory limit, disable swap protection, or alter checks.
    resource.setrlimit(resource.RLIMIT_FSIZE, (1024**3, 1024**3))
    cli = tool / 'src/lean/lake/Lake/CLI/Check.lean'
    nanoda = tool / 'bin/nanoda_bin'
    require(sha(cli) == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b', 'Changed Comparator source')
    require(sha(nanoda) == '8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8', 'Changed NanoDa')
    cli_text = cli.read_text()
    primitives = re.findall(r'``([\w.]+)', re.sub(r'--[^\n]*', '',
        cli_text[cli_text.index('def primitiveTargets'):cli_text.index('def builtinTargets')]))
    require(len(primitives) == 26, 'Changed primitive inventory')
    plan = read(ROOT / 'AUDIT_PLAN.json')
    for name, expected in plan['source_sha256'].items():
        require(sha(ROOT / name) == expected, 'Changed audit/statement source: ' + name)
    negative=plan['kernel_type_negative_control']
    require((ROOT/negative['path']).parent==ROOT/'negative_controls' and
            sha(ROOT/negative['path'])==negative['sha256'], 'Changed negative kernel fixture')
    inspector_folder = project / 'development/grouped_statement'
    for name, expected in plan['inspector_source_sha256'].items():
        require(sha(inspector_folder / (name + '.lean')) == expected, 'Changed existing inspector: ' + name)
    lib = ROOT / 'verified-lib'
    lib.mkdir(exist_ok=True)
    deps = [Path(entry['dir']) / '.lake/build/lib/lean'
            for entry in read(workspace / 'pinned-local-dependencies.json')['packages']]
    dependency_cleanliness = {}
    dependency_revisions = {}
    for entry in read(workspace / 'pinned-local-dependencies.json')['packages']:
        status = subprocess.check_output(['git', '-C', entry['dir'], 'status', '--porcelain',
            '--untracked-files=normal'], text=True)
        require(not status.strip(), 'Dirty pinned dependency: ' + entry['name'])
        revision = subprocess.check_output(['git', '-C', entry['dir'], 'rev-parse', 'HEAD'], text=True).strip()
        require(revision == bootstrap['dependencies'][entry['name']], 'Wrong dependency revision: ' + entry['name'])
        dependency_revisions[entry['name']] = revision
        dependency_cleanliness[entry['name']] = True
    compiler = subprocess.check_output([str(tool / 'bin/lean'), '--version'], text=True).strip()
    require('470d5ce1400764999581fd26d5d72b00d990b0f4' in compiler, 'Wrong Lean compiler')
    require(sha(tool / 'bin/lake') == '8ba83c98f76562d03b8dbc33f1057151ba6cbb121679dde76b2260ccc90495e1',
            'Changed pinned Lake executable')
    env = dict(os.environ, LEAN_PATH=':'.join(map(str, [lib, project / '.lake/build/lib/lean'] + deps)))
    env['PATH'] = str(tool / 'bin') + ':' + env.get('PATH', '')
    report = dict(success=False, started=time.time(), limits=limits,
        export_file_limit_bytes=1024**3,
        verifier_sha256=sha(Path(__file__)), cli_source_sha256=sha(cli), nanoda_sha256=sha(nanoda),
        sources=plan['source_sha256'], audit_plan_sha256=sha(ROOT / 'AUDIT_PLAN.json'),
        fresh_native_build_report_sha256=sha(workspace / 'FRESH_LAKE_BUILD_REPORT.json'),
        compiler=compiler, dependency_worktrees_clean=dependency_cleanliness,
        dependency_revisions=dependency_revisions,
        lake_binary_sha256=sha(tool / 'bin/lake'), leanexport_sha256=sha(tool / 'bin/leanexport'),
        subjects={}, commands=[], public_CI_pass=False, submission_performed=False)
    require(not (args.probe_module and args.probe_subject),'Choose one diagnostic mode')
    output = ROOT / ('COMPARISON_PROBE_REPORT.json' if args.probe_subject else
        'TYPE_PROBE_REPORT.json' if args.probe_module else 'REFEREE_VERIFICATION_REPORT.json')
    report['probe_only'] = bool(args.probe_module or args.probe_subject)
    reusable={}
    if args.reuse_native_audits:
        prior_path=args.reuse_native_audits.resolve()
        require(prior_path.parent==ROOT,'Audit receipt must belong to this isolated workspace')
        prior=read(prior_path)
        require(prior['fresh_native_build_report_sha256']==report['fresh_native_build_report_sha256']
                and prior['compiler']==compiler and prior['nanoda_sha256']==report['nanoda_sha256'],
                'Native build/compiler changed since the partial receipt')
        changed={name for name in set(prior['sources'])|set(plan['source_sha256'])
                 if prior['sources'].get(name)!=plan['source_sha256'].get(name)}
        require(changed<={'RefereeRootedChallenge.lean','InspectRefereeRootedChallenge.lean',
                          'InspectRefereeRootedNative.lean'},'Native audit dependency changed')
        outputs={'InspectRefereePublicationScope':'referee_full_scope.json',
                 'InspectRefereeStructurePorts':'referee_structure_ports.json',
                 'InspectRefereeArithmeticPorts':'referee_arithmetic_ports.json'}
        for module,output_name in outputs.items():
            rows=[row for row in prior['commands'] if row['name']==module and row['exit_code']==0]
            if rows and (lib/(module+'.olean')).is_file() and (ROOT/output_name).is_file() and \
                    prior['evidence_sha256'].get(output_name)==sha(ROOT/output_name):
                reusable[module]=dict(rows[-1],reused_source_bound_audit=True,
                    prior_partial_report=prior_path.name,prior_partial_report_sha256=sha(prior_path),
                    seconds_this_run=0)
        report['preserved_partial_audit_receipt']=dict(path=prior_path.name,sha256=sha(prior_path),
            whole_prior_run_not_relabelled=True,reused_modules=sorted(reusable))

    def run(command, name, timeout=600, cwd=ROOT, expected_kernel_rejection=False):
        start = time.monotonic()
        log = ROOT / (name + '.log')
        with log.open('w') as stream:
            done = subprocess.run(command, cwd=cwd, env=env, stdout=stream,
                stderr=subprocess.STDOUT, timeout=timeout)
        row = dict(name=name, executable=Path(command[0]).name, exit_code=done.returncode,
            seconds=round(time.monotonic()-start, 2), output_bytes=log.stat().st_size)
        if expected_kernel_rejection:
            text=log.read_text(errors='replace')
            require(done.returncode!=0 and '(kernel)' in text and 'declaration type mismatch' in text,
                    'Expected genuine kernel type mismatch was not observed: '+text[-3000:])
            row.update(expected_kernel_rejection=True,rejected_by_kernel=True)
        report['commands'].append(row)
        print(name, done.returncode, flush=True)
        if done.returncode and not expected_kernel_rejection:
            row['failure_tail'] = log.read_text(errors='replace')[-10000:]
            raise RuntimeError(row)

    def compile(module, folder=ROOT):
        if module in reusable:
            report['commands'].append(reusable[module])
            print(module,'reused unchanged source-bound audit',flush=True)
            return
        run([str(tool / 'bin/lean'), '-M', '6000', '-j', '1', '-o',
             str(lib / (module + '.olean')), str(folder / (module + '.lean'))], module, cwd=folder)

    def reject_bad_type():
        run([str(tool/'bin/lean'),'-M','6000','-j','1',str(ROOT/negative['path'])],
            'KernelTypeEqualityMustFail',cwd=ROOT/'negative_controls',expected_kernel_rejection=True)
        report['negative_controls']=dict(genuine_type_mismatch_rejected_by_kernel=True,
            source_sha256=negative['sha256'])

    try:
        if args.probe_subject:
            subject=args.probe_subject
            config=read(ROOT/plan['subjects'][subject]['config'])
            protected=dict(config,external_kernels={'nanoda':[str(nanoda)]})
            path=ROOT/('probe-'+subject.lower()+'.json')
            path.write_text(json.dumps(protected,indent=2)+'\n')
            targets=['Quot','Quot.mk','Quot.lift','Quot.ind']+primitives
            targets+=config['theorem_names']+config['definition_names']+config['permitted_axioms']
            exports=[]
            for side in ('challenge','solution'):
                module=config[side+'_module']
                compile(module)
                context=module
                entry=plan['subjects'][subject]
                if side=='solution' and bound_targets(entry):
                    context=entry['generated_helper_audit_module']
                    compile(context)
                    helpers=read(ROOT/'referee_generated_helper_targets.json')
                    checked_helper_targets(subject,entry,config,helpers)
                    report['generated_helper_targets']=helpers
                export=ROOT/(module+'-probe.ndjson')
                with export.open('w') as stream, (ROOT/(module+'-probe-export.log')).open('w') as errors:
                    done=subprocess.run([str(tool/'bin/leanexport'),context,'--',*targets],
                        cwd=ROOT,env=env,stdout=stream,stderr=errors,timeout=600)
                require(done.returncode==0,'Diagnostic export failed: '+module)
                exports.append(export)
            run([str(tool/'bin/lake'),'comparator','--config='+str(path),
                '--challenge-from-export='+str(exports[0]),'--solution-from-export='+str(exports[1])],
                subject.lower()+'-comparison-probe',timeout=1200)
            report['success']=True
            return
        if args.probe_module:
            if args.probe_module=='ArithmeticTypePair':
                compile('InspectRefereeArithmeticChallenge')
                compile('InspectRefereeArithmeticNative')
            elif args.probe_module=='KernelTypeEqualityMustFail':
                reject_bad_type()
            else:
                compile(args.probe_module)
            report['success']=True
            return
        for module in plan['auditor_modules']:
            compile(module, inspector_folder)
        for subject, entry in plan['subjects'].items():
            config = read(ROOT / entry['config'])
            source = (ROOT / (config['challenge_module'] + '.lean')).read_text()
            require(len(source.splitlines()) <= 1000 and len(source.encode()) <= 102400, 'Challenge cap exceeded')
            require(all(token not in source for token in ('run_elab', 'import all Lean.Meta', '._proof_')), 'Forbidden statement manipulation')
            require(not re.search(r'attribute \[local instance \d+', source), 'Numeral instance priority override')
            compile(config['challenge_module'])
            compile(config['solution_module'])
            for module in entry['audit_modules']:
                compile(module)
            if subject != 'Arithmetic':
                same_types(read(ROOT / ('referee_' + subject.lower() + '_native_types.json')),
                           read(ROOT / ('referee_' + subject.lower() + '_challenge_types.json')))
            axiom_check(read(ROOT / ('referee_' + subject.lower() + '_native_axioms.json')))
            if subject == 'Arithmetic':
                compile('RefereeArithmeticBinding')
                compile(entry['generated_helper_audit_module'])
                checked_helper_targets(subject,entry,config,read(ROOT/'referee_generated_helper_targets.json'))
        compile('InspectRefereeArithmeticKernelTypes')
        kernel_types=read(ROOT/'referee_arithmetic_kernel_types.json')
        certified_types('Arithmetic',read(ROOT/'referee_arithmetic_native_types.json'),
            read(ROOT/'referee_arithmetic_challenge_types.json'),kernel_types)
        reject_bad_type()
        for module in plan['reconstruction_modules']:
            compile(module)
        axiom_check(read(ROOT / 'referee_full_scope.json'))
        axiom_check(read(ROOT / 'referee_paper_links_axioms.json'))
        for entry in plan['subjects'].values():
            if 'port_module' in entry:
                compile(entry['port_module'])
        compile(plan['generated_support_module'])
        generated = read(ROOT / 'referee_generated_support.json')
        require(generated['no_source_proposition_omitted'] is True, 'Omitted source proposition')
        axiom_check(generated['native_audit'])
        for subject, entry in plan['subjects'].items():
            config = read(ROOT / entry['config'])
            require(set(config['permitted_axioms']) == PERMITTED, 'Changed permitted axioms')
            helpers=checked_helper_targets(subject,entry,config,
                read(ROOT/'referee_generated_helper_targets.json') if subject=='Arithmetic' else None)
            key = subject.lower()
            data = read(ROOT / ('referee_' + key + '_data.json'))
            roles = partition(data, config)
            generated_subject = generated['subjects'][key]
            require(generated_subject['data_inventory'] == data, 'Stale support inventory')
            require({row['source'] for row in generated_subject['mappings']} == set(data['propositions']), 'Incomplete support map')
            bindings = []
            support = list(generated_subject['native_export_roots'])
            if subject == 'Arithmetic':
                support += [row['certificate'] for row in kernel_types['certificates']]
            if 'port_module' in entry:
                bound = read(ROOT / ('referee_' + key + '_ports.json'))
                axiom_check(bound['native_audit'])
                bindings = bound['bindings']
                support += bound['principal_roots']
                support += [row[field] for row in bindings for field in ('satisfaction', 'uniqueness')]
            dag = port_dag(subject, data, bindings, plan)
            protected = dict(config, external_kernels={'nanoda': [str(nanoda)]})
            protected_file = ROOT / ('protected-' + key + '.json')
            protected_file.write_text(json.dumps(protected, indent=2) + '\n')
            targets = ['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind'] + config['theorem_names']
            targets += config['definition_names'] + config['permitted_axioms'] + primitives
            exports = []
            for side in ('challenge', 'solution'):
                module = config[side + '_module']
                export = ROOT / (module + '.ndjson')
                export_targets = targets + (sorted(set(support)) if side == 'solution' else [])
                # Export stdout must remain NDJSON, not a mixed diagnostic log.
                with export.open('w') as stream, (ROOT / (module + '-export-errors.log')).open('w') as errors:
                    start = time.monotonic()
                    context = ('InspectReferee'+subject+'Ports'
                        if subject in ('Arithmetic','Structure') and side=='solution' else module)
                    done = subprocess.run([str(tool / 'bin/leanexport'), context, '--', *export_targets],
                        cwd=ROOT, env=env, stdout=stream, stderr=errors, timeout=600)
                report['commands'].append(dict(name=module+'-export', executable='leanexport',
                    exit_code=done.returncode, export_context_module=context, seconds=round(time.monotonic()-start, 2),
                    output_bytes=export.stat().st_size))
                require(done.returncode == 0, 'Export failed: ' + module)
                exports.append(export)
            run([str(tool / 'bin/lake'), 'comparator', '--config=' + str(protected_file),
                 '--challenge-from-export=' + str(exports[0]), '--solution-from-export=' + str(exports[1])],
                 key + '-official-comparator', timeout=1200)
            require(set(config['definition_names']) == set(plan['ports'][subject]) |
                    set(entry['supporting_proof_definition_targets']), 'Unclassified definition target')
            require(set(entry['supporting_proof_definition_targets']) <= set(data['propositions']),
                    'A supporting proof definition must have proposition-valued type')
            report['subjects'][subject] = dict(roles=roles, data_port_dag=dag,
                **certified_types(subject,read(ROOT / ('referee_' + key + '_native_types.json')),
                    read(ROOT / ('referee_' + key + '_challenge_types.json')),kernel_types if subject=='Arithmetic' else None),
                official_Comparator_default_kernel_NanoDa_pass=True,
                challenge_sha256=sha(ROOT / (config['challenge_module'] + '.lean')),
                solution_sha256=sha(ROOT / (config['solution_module'] + '.lean')),
                comparator=protected, all_generated_propositions_retained_in_support=True,
                strictly_checked_generated_supporting_targets=helpers)
            report['subjects'][subject].update(native_support_export_roots=sorted(set(support)),
                native_export_context_module=('InspectReferee'+subject+'Ports'
                    if subject in ('Arithmetic','Structure') else config['solution_module']))
            output.write_text(json.dumps(report, indent=2) + '\n')
        for name, expected in plan['source_sha256'].items():
            require(sha(ROOT / name) == expected, 'Source changed during verification')
        report['success'] = True
    except Exception as error:
        report['error'] = type(error).__name__ + ': ' + str(error)
        raise
    finally:
        report['finished'] = time.time()
        report['memory_peak_bytes'] = int((group / 'memory.peak').read_text())
        report['evidence_sha256'] = {path.name: sha(path) for path in ROOT.glob('referee_*.json')}
        output.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
