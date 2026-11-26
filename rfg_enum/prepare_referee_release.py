"""Add the repaired profiles while preserving all historical proof evidence.

--layout-only adds two readable Lake source-directory libraries. The release
selection is written only after the source-bound official report passes.
No public push, registry submission or CI dispatch is performed.
"""
from pathlib import Path
import argparse
import copy
import hashlib
import json
import re
import sys

BASE = Path(__file__).resolve().parent
FORMAL = BASE / 'formal'
REV = FORMAL / 'development/referee_revision'
sys.path.insert(0, str(FORMAL / 'scripts'))
from prepare_linked_release import row_mapping
from rfg_enum.build_referee_interfaces import named


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, data):
    path.write_bytes((json.dumps(data, indent=2) + '\n').encode())


def layout():
    path = FORMAL / 'lakefile.toml'
    marker = '# BEGIN REFEREE-REPAIRED INTERFACE LIBRARIES'
    original = path.read_text(encoding='utf-8').split(marker)[0].rstrip() + '\n'
    original = re.sub(r'(?m)^defaultTargets = .*$',
        'defaultTargets = ["EnumReferee"]', original)
    plan = read(REV / 'AUDIT_PLAN.json')
    additions = ['\n' + marker]
    for name, folder, roots in [
        ('EnumRefereeInspectors', 'development/grouped_statement', plan['auditor_modules']),
        ('EnumReferee', 'development/referee_revision',
            sorted(Path(name).stem for name in plan['source_sha256']
                   if not name.startswith('Inspect')))]:
        additions += ['[[lean_lib]]', 'name = ' + json.dumps(name),
            'srcDir = ' + json.dumps(folder), 'roots = [']
        additions += ['  ' + json.dumps(module) + ',' for module in roots]
        additions += [']', '']
    path.write_bytes((original + '\n'.join(additions)).encode())


def mapping():
    rows = copy.deepcopy(row_mapping())
    structure = dict(zip(('everyRootGeometry', 'singleEntryAndReversal', 'edgeBoundAndWitnesses',
        'ordinarySpecies', 'uniqueEntrySpecies', 'support', 'rootedCycleIndex', 'closedUnpointedCycleIndex'),
        ('every_root_geometry', 'single_entry_and_reversal', 'sharp_edge_bound',
         'every_root_species', 'unique_entry_species', 'support_structure',
         'rooted_cycle_index', 'unpointed_cycle_index')))
    S = 'ReducibleFlow.Statement.'
    for row in rows.values():
        if row['role'] == 'verified_support':
            row['reconstruction'] = 'referee_full_publication_scope'
            row['scope_authorization'] = row['scope_authorization'].replace(
                'including explicit self-core and flat-strong ports', 'including the explicit flat-strong recurrence')
            continue
        old = row['compared_declarations'][0].removeprefix(S)
        if old == 'rooted_enumeration_package':
            field = row['specification_fields'][0].split('.')[-1]
            targets = {'identities': ['rooted_identities'],
                'labeled': ['rooted_labeled_counts', 'rooted_exit_counts'],
                'equivariant': ['rooted_unlabeled_counts']}[field]
        elif old == 'rooted_normal_form_package':
            targets = ['rooted_normal_form']
        elif old == 'publication_structure_package':
            targets = [structure[item.split('.')[-1]] for item in row['specification_fields']]
        elif old == 'publicationArithmetic':
            targets = [named(item.split('.')[-1]) for item in row['specification_fields']]
        else:
            assert old == 'flat_strong_family_package'
            targets = [old]
        row['compared_declarations'] = [S + name for name in targets]
    return rows


def select():
    from rfg_enum.validate_referee_release import validate
    validate(require_selection=False)
    report = read(REV / 'evidence/REFEREE_VERIFICATION_REPORT.json')
    assert report['success'] is True
    assert all(row['official_Comparator_default_kernel_NanoDa_pass']
               for row in report['subjects'].values())
    for name, expected in report['sources'].items():
        assert sha(REV / name) == expected, name
    original = read(FORMAL / 'INTERFACE_COVERAGE.json')
    routes = mapping()
    coverage = copy.deepcopy(original)
    coverage.update(schema_version=3,
        scope='Three independent referee-repaired entries; one paper; 44 principal rows and 30 fully verified supporting rows.',
        extra_principal_family=None,
        extra_selfcore_program_certificate='Fully proved supporting material under the referee alternative; not a count-only registry placeholder.',
        official_validation='development/referee_revision/evidence/REFEREE_VERIFICATION_REPORT.json',
        reconstruction='referee_full_publication_scope')
    for row in coverage['rows']:
        for key in ('compared_declarations', 'specification_fields', 'supporting_group',
                    'scope_authorization', 'reconstruction'):
            row.pop(key, None)
        row.update(routes[row['id']])
    entries = {}
    metadata_template = (FORMAL / 'formalization.yaml').read_text(encoding='utf-8')
    titles = dict(rooted='Rooted Reducible Flow Graph Enumeration',
        structure='Every-Root Reducibility and Graph Counting Species',
        arithmetic='Inverse-Contraction Recurrences and Root Elections')
    for subject in ('Rooted', 'Structure', 'Arithmetic'):
        key = subject.lower()
        metadata = metadata_template.replace(
            'name: Exact Enumeration of Reducible Flow Graphs and Root Elections',
            'name: ' + titles[key], 1)
        (FORMAL / ('palomar/' + key + '-formalization.yaml')).write_bytes(metadata.encode())
        config_path = REV / (key + '-comparator.json')
        config = read(config_path)
        challenge = REV / (config['challenge_module'] + '.lean')
        solution = REV / (config['solution_module'] + '.lean')
        entries[key] = dict(challenge=challenge.relative_to(FORMAL).as_posix(),
            solution=solution.relative_to(FORMAL).as_posix(),
            comparator=config_path.relative_to(FORMAL).as_posix(),
            metadata='palomar/' + key + '-formalization.yaml',
            metadata_sha256=sha(FORMAL / ('palomar/' + key + '-formalization.yaml')),
            challenge_sha256=sha(challenge), solution_sha256=sha(solution),
            comparator_sha256=sha(config_path), lines=len(challenge.read_bytes().splitlines()),
            bytes=challenge.stat().st_size, compared_theorems=len(config['theorem_names']),
            specified_values=len(config['definition_names']))
    coverage['entries'] = entries
    coverage['final_scope_source_sha256'] = sha(REV / 'RefereePublicationScope.lean')
    coverage['final_scope_audit_sha256'] = sha(REV / 'evidence/referee_full_scope.json')
    assert len(coverage['rows']) == 74
    assert sum(row['role'] == 'principal' for row in coverage['rows']) == 44
    assert sum(row['role'] == 'verified_support' for row in coverage['rows']) == 30
    write(FORMAL / 'REFEREE_INTERFACE_COVERAGE.json', coverage)
    release = dict(schema_version=1, entries=entries,
        coverage='REFEREE_INTERFACE_COVERAGE.json',
        coverage_sha256=sha(FORMAL / 'REFEREE_INTERFACE_COVERAGE.json'),
        verification_report=coverage['official_validation'],
        verification_report_sha256=sha(REV / 'evidence/REFEREE_VERIFICATION_REPORT.json'),
        audit_plan_sha256=sha(REV / 'AUDIT_PLAN.json'),
        lakefile_sha256=sha(FORMAL / 'lakefile.toml'),
        dependency_lock_sha256=sha(FORMAL / 'lake-manifest.json'),
        historic_release='palomar/LINKED_RELEASE.json',
        historical_receipts_not_relabelled=True, public_CI_pass=False, submission_performed=False)
    write(FORMAL / 'palomar/REFEREE_RELEASE.json', release)
    write(FORMAL / 'palomar/ACTIVE_RELEASE.json', dict(
        release='palomar/REFEREE_RELEASE.json', sha256=sha(FORMAL / 'palomar/REFEREE_RELEASE.json')))
    sizes=' / '.join(str(entries[key]['lines']) for key in ('rooted','structure','arithmetic'))
    (FORMAL/'palomar/README.txt').write_text('''THREE LINKED ENUMERATION ENTRIES -- CURRENT RELEASE
=================================================

Start at ACTIVE_RELEASE.json. It selects REFEREE_RELEASE.json and the
source-bound independent referee-repaired interfaces. Do not use the older
LINKED_RELEASE.json as the current release: it is a frozen, superseded
7 November control, preserved byte-for-byte with its historical hashes.

One paper and one monorepo; three interfaces:
1. Rooted labeled/unlabeled enumeration and contraction normal forms.
2. Every-root structure/species and the explicit flat-strong DAG formula.
3. Inverse-contraction recurrences, header moments and root elections.

The older self-core and refined DP algorithms remain fully verified support,
not additional count-only registry claims. All 74 original theorem-level
statements and all 37 exact-family certificates are retained: 44 statements
are represented by principal packages and 30 are supporting library results.
REFEREE_INTERFACE_COVERAGE.json records the checked routes. The supplement's
PAPER_FORMAL_MAP.json gives reviewed mathematical proof links, including
multi-theorem coverage where required, and distinguishes native Solution
proofs from the untrusted Challenge problem statements.

Current Challenge line counts (Rooted / Structure / Arithmetic): '''+sizes+'''.
Each is below 100 KiB. Arithmetic's Values abbreviations and Determined
notation improve readability without removing any of the 91 data equations.
The six carrier stages, their uniqueness proofs and checked dependency DAG
remain. Challenge-only sorry is specification syntax, never proof evidence.
No native_decide or additional permitted logical axiom is introduced.

The selected release requires fresh source-bound type/axiom/value audits,
strict checks for three generated bounds lemmas as support only, complete
official Comparator/default-kernel/NanoDa checks and the canonical pinned
Lake build. Reports are in development/referee_revision/evidence/; the
fail-closed validator is python -m rfg_enum.validate_referee_release.
No historical diagnostic is relabelled as evidence for changed sources.
CANDIDATE_STATUS.json is a generation-time receipt, not the selected release
status; use ACTIVE_RELEASE.json and the source-bound reports for clearance.

Still separate: monorepo checkout-size/privacy gates, immutable public commit,
author-authorized push and public CI, and three Palomar registrations.
No push, CI dispatch or submission is performed by preparing this release.
''',encoding='utf-8')
    (FORMAL/'palomar/LINKED_RELEASE.SUPERSEDED.txt').write_text(
        'LINKED_RELEASE.json is a frozen historical control, NOT the current release.\n'
        'Follow ACTIVE_RELEASE.json -> REFEREE_RELEASE.json instead.\n'
        'Historical LINKED_RELEASE.json SHA-256: '+sha(FORMAL/'palomar/LINKED_RELEASE.json')+'\n',encoding='utf-8')
    print({'selected': list(entries), 'original_rows': 74, 'principal': 44, 'support': 30})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--layout-only', action='store_true')
    args = parser.parse_args()
    layout()
    if not args.layout_only:
        select()
