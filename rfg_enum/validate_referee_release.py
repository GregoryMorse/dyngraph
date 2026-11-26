"""Fail-closed local validation of the new reports and 74-row release map."""
from pathlib import Path
import json
import hashlib
import re
import sys
import tomllib

BASE = Path(__file__).resolve().parent
FORMAL = BASE / 'formal'
REV = FORMAL / 'development/referee_revision'
EVIDENCE = REV / 'evidence'
sys.path.insert(0, str(REV))
from verify_referee_release import same_types, certified_types, port_dag, partition, axiom_check, require, checked_helper_targets
from rfg_enum.prepare_referee_release import mapping


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate(require_selection=True, require_layout_build=True):
    plan = read(REV / 'AUDIT_PLAN.json')
    report = read(EVIDENCE / 'REFEREE_VERIFICATION_REPORT.json')
    require(report['success'] is True, 'Official verification incomplete')
    require(report['probe_only'] is False, 'A diagnostic probe is not release verification')
    require(report['verifier_sha256'] == sha(REV / 'verify_referee_release.py'), 'Changed verifier')
    require(report['audit_plan_sha256'] == sha(REV / 'AUDIT_PLAN.json'), 'Stale audit plan')
    require(report['sources'] == plan['source_sha256'], 'Stale source map')
    for name, expected in plan['source_sha256'].items():
        require(sha(REV / name) == expected, 'Changed statement/audit ' + name)
    for name, expected in plan['inspector_source_sha256'].items():
        require(sha(FORMAL / 'development/grouped_statement' / (name + '.lean')) == expected,
                'Changed original inspector ' + name)
    require(report['cli_source_sha256'] == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b', 'Comparator pin changed')
    require(report['nanoda_sha256'] == '8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8', 'NanoDa pin changed')
    require(report['lake_binary_sha256'] == '8ba83c98f76562d03b8dbc33f1057151ba6cbb121679dde76b2260ccc90495e1', 'Lake pin changed')
    require('470d5ce1400764999581fd26d5d72b00d990b0f4' in report['compiler'], 'Wrong compiler')
    locked = {row['name']: row['rev'] for row in read(FORMAL / 'lake-manifest.json')['packages']}
    require(report['dependency_revisions'] == locked and len(locked) == 9 and
            report['dependency_worktrees_clean'] == {name: True for name in locked}, 'Wrong or dirty dependencies')
    limits = report['limits']
    require(0 < int(limits['memory.max']) <= 8*1024**3 and limits['memory.swap.max'] == '0', 'Uncapped job')
    require(0 < int(limits['pids.max']) <= 64, 'Task cap missing')
    negatives=[row for row in report['commands'] if row.get('expected_kernel_rejection')]
    require(len(negatives)==1 and negatives[0]['name']=='KernelTypeEqualityMustFail' and
            negatives[0]['exit_code']!=0 and negatives[0]['rejected_by_kernel'] is True, 'Missing genuine kernel negative control')
    require(report['commands'] and all(row['exit_code']==0 for row in report['commands']
            if not row.get('expected_kernel_rejection')), 'Failed verification command')
    require('preserved_partial_audit_receipt' not in report and
            not any(row.get('reused_source_bound_audit') for row in report['commands']),
            'Final release requires fresh audits, not reused partial diagnostics')
    fixture=plan['kernel_type_negative_control']
    require(sha(REV/fixture['path'])==fixture['sha256'] and
            report['negative_controls']==dict(genuine_type_mismatch_rejected_by_kernel=True,
            source_sha256=fixture['sha256']), 'Changed negative kernel control')
    require(len([row for row in report['commands'] if row['executable'] == 'lake']) == 3,
            'All three official comparisons required')
    for name, expected in report['evidence_sha256'].items():
        require(sha(EVIDENCE / name) == expected, 'Changed evidence ' + name)
    generated = read(EVIDENCE / 'referee_generated_support.json')
    require(generated['no_source_proposition_omitted'] is True, 'Missing generated support')
    axiom_check(generated['native_audit'])
    axiom_check(read(EVIDENCE / 'referee_full_scope.json'))
    from rfg_enum.generate_formal_paper_map import build_rows
    expected_links = {link['declaration'] for row in build_rows() for link in row['proof_links']}
    link_axioms = read(EVIDENCE / 'referee_paper_links_axioms.json')
    link_types = read(EVIDENCE / 'referee_paper_links_types.json')
    axiom_check(link_axioms)
    require(set(link_axioms['roots']) == expected_links and
            {row['name'] for row in link_types['declarations']} == expected_links,
            'Incomplete semantic paper proof-link audit')
    require('InspectRefereePaperLinks' in plan['reconstruction_modules'],
            'Native theorem-kind/type/axiom crosswalk check omitted')
    subjects = {}
    for subject, entry in plan['subjects'].items():
        key = subject.lower()
        config = read(REV / entry['config'])
        helpers = checked_helper_targets(subject,entry,config,
            read(EVIDENCE/'referee_generated_helper_targets.json') if subject=='Arithmetic' else None)
        require(set(config['theorem_names']) == set(entry['principal_targets']) |
                set(entry['supporting_theorem_targets']) and
                not set(entry['principal_targets']) & set(entry['supporting_theorem_targets']),
                'Principal/supporting theorem target partition changed')
        data = read(EVIDENCE / ('referee_' + key + '_data.json'))
        require(set(config['definition_names']) == set(plan['ports'][subject]) |
                set(entry['supporting_proof_definition_targets']) and
                set(entry['supporting_proof_definition_targets']) <= set(data['propositions']),
                'Non-propositional or unclassified supporting definition target')
        require(data['module'] == config['challenge_module'], 'Wrong Challenge data audit')
        roles = partition(data, config)
        bound = read(EVIDENCE / ('referee_' + key + '_ports.json')) if 'port_module' in entry else None
        if bound:
            axiom_check(bound['native_audit'])
        dag = port_dag(subject, data, bound['bindings'] if bound else [], plan)
        type_check = certified_types(subject,read(EVIDENCE / ('referee_' + key + '_native_types.json')),
            read(EVIDENCE / ('referee_' + key + '_challenge_types.json')),
            read(EVIDENCE/'referee_arithmetic_kernel_types.json') if subject=='Arithmetic' else None)
        count = type_check['exact_type_matches']
        axiom_check(read(EVIDENCE / ('referee_' + key + '_native_axioms.json')))
        actual = report['subjects'][subject]
        if subject=='Arithmetic':
            certificates=read(EVIDENCE/'referee_arithmetic_kernel_types.json')['certificates']
            require({row['certificate'] for row in certificates}<=set(actual['native_support_export_roots'])
                    and actual['native_export_context_module']=='InspectRefereeArithmeticPorts',
                    'Kernel type certificates absent from the protected native export')
        require(all(actual[field]==value for field,value in type_check.items()), 'Stale type certificates')
        require(actual['roles'] == roles and actual['data_port_dag'] == dag and
                actual['exact_type_matches'] == count and
                actual['official_Comparator_default_kernel_NanoDa_pass'] is True, 'Incomplete subject ' + key)
        mapped = generated['subjects'][key]
        require(mapped['data_inventory'] == data and
                {row['source'] for row in mapped['mappings']} == set(data['propositions']), 'Incomplete support ' + key)
        challenge = REV / (config['challenge_module'] + '.lean')
        source = challenge.read_text(encoding='utf-8')
        require(len(source.splitlines()) <= 1000 and challenge.stat().st_size <= 102400, 'Statement cap')
        require(all(token not in source for token in ('run_elab', 'import all Lean.Meta', '._proof_')),
                'Trusted-statement mutation/generated target')
        require(not re.search(r'attribute \[local instance \d+', source), 'Priority override')
        require(actual['strictly_checked_generated_supporting_targets']==helpers,
                'Unverified generated supporting target')
        require(actual['challenge_sha256'] == sha(challenge), 'Wrong compared Challenge')
        require(actual['solution_sha256'] == sha(REV / (config['solution_module'] + '.lean')), 'Wrong Solution')
        require(actual['comparator']['theorem_names'] == config['theorem_names'] and
                actual['comparator']['definition_names'] == config['definition_names'], 'Wrong comparison targets')
        subjects[key] = dict(lines=len(source.splitlines()), bytes=challenge.stat().st_size,
            named_principal_targets=len(entry['principal_targets']),
            compared_supporting_theorems=len(entry['supporting_theorem_targets']), exact_type_matches=count,
            specified_values=len(config['definition_names']),
            official_Comparator_default_kernel_NanoDa_pass=True)
    require('selfcoreCount' not in (REV / 'RefereeStructureChallenge.lean').read_text(), 'Count-only self-core returned')
    structure = (REV / 'RefereeStructureChallenge.lean').read_text()
    require('def dagTable' in structure and 'def coverageTargets' in structure and
            'def flatStrongFormula' in structure and
            'def flatStrongNumber (n : Nat) : Nat := (flatStrongFormula n).toNat' in structure,
            'Explicit flat-strong program missing')
    if require_layout_build:
        index = read(EVIDENCE / 'FINAL_LAKE_EVIDENCE_INDEX.json')
        require(index['verifier_sha256'] == sha(REV / 'server_verify_layout.py'), 'Changed layout verifier')
        for name, expected in index['files'].items():
            require(sha(EVIDENCE / name) == expected, 'Changed final layout evidence ' + name)
        native = read(EVIDENCE / 'NATIVE_ENVIRONMENT_AXIOMS.json')
        require(native['unexpected_axiom_declarations'] == [] and
                native['semantic_proof_names_missing'] == [] and native['semantic_proof_names'] == 9399,
                'Original native axiom/semantic coverage failure')
        require(native['audited_actual_declarations'] == len(native['declarations']) and
                all(set(row['axioms']) <= {'propext','Quot.sound','Classical.choice'}
                    for row in native['declarations']), 'Incomplete native environment audit')
        configuration = read(EVIDENCE / 'REFEREE_LAKE_CONFIGURATION_REPORT.json')
        require(configuration['success'] is True and configuration['exit_code'] == 0 and
                configuration['canonical_Lake_configuration_load_pass'] is True, 'Configuration load failed')
        require(all(sha(FORMAL / name) == expected for name, expected in configuration['inputs'].items()),
                'Stale canonical configuration load')
        require(sha(EVIDENCE / 'BASE_LAKE_BUILD_REPORT.json') == report['fresh_native_build_report_sha256'],
                'Wrong fresh native build baseline')
        fresh = read(EVIDENCE / 'FINAL_LAKE_BUILD_REPORT.json')
        require(fresh['success'] is True and fresh['completed'] == fresh['total_modules'], 'Layout build incomplete')
        require(fresh['public_Lake_config_sha256'] == sha(FORMAL / 'lakefile.toml') and
                fresh['public_lock_sha256'] == sha(FORMAL / 'lake-manifest.json'), 'Stale layout build')
        lake = tomllib.loads((FORMAL / 'lakefile.toml').read_text())
        modules = {}
        for lib in lake['lean_lib']:
            for module in lib['roots']:
                require(module not in modules, 'Duplicate configured module')
                modules[module] = FORMAL / lib.get('srcDir', '.') / (module.replace('.', '/') + '.lean')
        passed = {}
        for line in (EVIDENCE / 'FINAL_LAKE_MODULES.jsonl').read_text().splitlines():
            row = json.loads(line)
            if row['exit_code'] == 0:
                passed[row['module']] = row['source_sha256']
        require(len(modules) == fresh['total_modules'], 'Wrong build inventory')
        require(all(passed.get(name) == sha(path) for name, path in modules.items()), 'Unbuilt or changed Lake source')
    if require_selection:
        release = read(FORMAL / 'palomar/REFEREE_RELEASE.json')
        active = read(FORMAL / 'palomar/ACTIVE_RELEASE.json')
        require(active == dict(release='palomar/REFEREE_RELEASE.json',
                               sha256=sha(FORMAL / 'palomar/REFEREE_RELEASE.json')), 'Stale active profile')
        coverage = read(FORMAL / 'REFEREE_INTERFACE_COVERAGE.json')
        require(release['coverage_sha256'] == sha(FORMAL / 'REFEREE_INTERFACE_COVERAGE.json') and
                release['verification_report_sha256'] == sha(EVIDENCE / 'REFEREE_VERIFICATION_REPORT.json'), 'Stale release evidence')
        inventory = read(FORMAL / 'evidence/STATEMENT_INVENTORY.json')
        proofs = read(FORMAL / 'evidence/proof_map.json')
        expected = mapping()
        require(len(coverage['rows']) == len(inventory) == len(proofs) == len(expected) == 74, 'Missing original row')
        require(len({row['id'] for row in coverage['rows']}) == 74, 'Duplicate coverage row')
        indexed = {row['id']: row for row in inventory}
        for row in coverage['rows']:
            identifier = row['id']
            require(all(row.get(key) == value for key, value in expected[identifier].items()), 'Wrong route ' + identifier)
            require(row['preserved_proof_roots'] == proofs[identifier]['lean_theorems'] and
                    row['original_statement_sha256'] == indexed[identifier]['statement_sha256'], 'Changed original proof ' + identifier)
            if row['role'] == 'principal':
                entry = release['entries'][row['entry']]
                config = read(FORMAL / entry['comparator'])
                require(set(row['compared_declarations']) <= set(config['theorem_names']), 'Uncompared principal ' + identifier)
        require(coverage['principal_rows'] == 44 and coverage['supporting_rows'] == 30, 'Scope drift')
        require(coverage['final_scope_source_sha256'] == sha(REV / 'RefereePublicationScope.lean') and
                coverage['final_scope_audit_sha256'] == sha(EVIDENCE / 'referee_full_scope.json'), 'Stale scope reconstruction')
        require(release['entries'] == coverage['entries'], 'Profile/coverage mismatch')
        require(release['lakefile_sha256'] == sha(FORMAL / 'lakefile.toml') and
                release['dependency_lock_sha256'] == sha(FORMAL / 'lake-manifest.json'), 'Changed release config')
        for entry in release['entries'].values():
            for field in ('challenge', 'solution', 'comparator', 'metadata'):
                require(sha(FORMAL / entry[field]) == entry[field + '_sha256'], 'Changed release ' + field)
    return dict(all_three_source_bound_Comparator_Lean_NanoDa_pass=True,
        full_native_scope_reconstruction_pass=True, original_obligations=74,
        semantic_paper_links_native_theorem_type_and_axiom_audit_pass=True,
        distinct_mathematical_proof_links=len(expected_links),
        principal_rows=44, author_approved_supporting_rows=30, subjects=subjects,
        selfcore_extra_program_retained_as_verified_support=True,
        release_source_layout_complete=require_selection,
        canonical_Lake_configuration_load_pass=require_layout_build,
        clean_Lake_build_pass=require_layout_build, public_CI_pass=False,
        submission_performed=False)


if __name__ == '__main__':
    print(json.dumps(validate(), indent=2))
