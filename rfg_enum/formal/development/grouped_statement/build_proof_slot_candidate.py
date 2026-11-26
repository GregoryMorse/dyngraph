"""Use kernel-checked proof slots where they shorten a data declaration.

This is not source minification: declarations keep separate readable bodies
and unchanged mathematical types and values. The input diagnostic proves
definitional equality after replacing only proof subterms. No principal or
helper declaration is deleted by this rendering. Independent checks follow.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import textwrap

ROOT = Path(__file__).resolve().parent
PROFILES = {
    'structure': ('explicit_principal_structure', 'PublicationStructure', 'CompactStructure'),
    'elections': ('explicit_kernel', 'KernelElection', 'CompactElection'),
}


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def build(profile):
    source_directory, old_stem, stem = PROFILES[profile]
    directory = ROOT / ('proof_slots_' + profile)
    directory.mkdir(exist_ok=True)
    source = ROOT / source_directory / (old_stem + 'Challenge.lean')
    original = source.read_text(encoding='utf-8')
    source_config = read(ROOT / source_directory / 'comparator.json')
    registered = set(source_config['definition_names'])
    diagnostic_path = ROOT / 'PROOF_SLOT_REPRINTS.json'
    diagnostic = read(diagnostic_path)
    assert diagnostic['nonproof_subterms_erased'] is False
    text = original
    changed = []
    for row in diagnostic['declarations']:
        assert row['native_value_definitionally_equal']
        assert row['native_value_type_definitionally_equal']
        assert row['reprinted_body_reelaborated_definitionally_equal']
        assert row['proof_subterms_replaced'] + row.get('record_projections_reduced', 0) > 0
        full_name = row['name']
        if full_name in registered:
            continue
        namespace = next(part for part in ('Formal', 'Statement')
                         if full_name.startswith('ReducibleFlow.' + part + '.'))
        short = full_name.removeprefix('ReducibleFlow.' + namespace + '.')
        begin = text.index('namespace ReducibleFlow.' + namespace + '\n')
        finish = text.index('end ReducibleFlow.' + namespace + '\n', begin)
        region = text[begin:finish]
        matches = list(re.finditer(r'(?m)^(?:noncomputable )?(def|abbrev)\s+' +
            re.escape(short) + r'(?=[\s(:{])', region))
        if not matches:
            continue
        assert len(matches) == 1, full_name
        hit = matches[0]
        boundary = re.search(r'(?m)^(?:(?:noncomputable )?(?:def|abbrev|theorem|structure|'
            r'inductive|instance|class)\b|attribute\b|end\b)', region[hit.end():])
        end = hit.end() + boundary.start() if boundary else len(region)
        previous = region[hit.start():end]
        # No unresolved/private compiler expression is admitted by formatting.
        # The independent compiler and value-hole audit remain mandatory.
        if any(token in row['type'] + row['value'] for token in ('✝', '?m.', '_private.', '⋯')):
            continue
        # An atomic coercion in function position needs explicit grouping:
        # otherwise `GraphIso ↑first ↑second` reparses as a function cast
        # applied to the second subtype value in this standalone context.
        value_text = re.sub(r'↑([A-Za-z_][\w.\']*)', r'(↑\1)', row['value'])
        replacement = (hit[1] + ' ' + short + ' :\n' +
            textwrap.indent(row['type'], '  ') + ' :=\n' +
            textwrap.indent(value_text, '  ') + '\n\n')
        saving = len(previous.splitlines()) - len(replacement.splitlines())
        # finListing's original proof-only helper is absent from the new
        # native structural closure. Reprint its typed proof slots even if
        # the fully explicit standalone signature is one line longer.
        source_repair = profile == 'structure' and full_name in {
            'ReducibleFlow.Formal.finListing', 'ReducibleFlow.Formal.rootedFamilySetoid',
            'ReducibleFlow.Formal.sccSetoid', 'ReducibleFlow.Statement.ueeSetoid'}
        source_repair |= full_name == 'ReducibleFlow.Formal.graphFamilyPlainSetoid'
        if saving < 1 and not source_repair:
            continue
        text = text[:begin + hit.start()] + replacement + text[begin + end:]
        changed.append(dict(name=full_name, lines_saved=saving,
            proof_subterms_replaced=row['proof_subterms_replaced'],
            record_projections_reduced=row.get('record_projections_reduced', 0),
            native_value_definitionally_equal=True))
    # Imported notation includes →o. Keep an explicit separator before a
    # following identifier, preserving the native function-arrow syntax.
    text = re.sub(r'→(?=[A-Za-z_])', '→ ', text)
    # The original data terms use classical decisions on arbitrary graph
    # predicates. Keep a low-priority fallback, preserving constructive and
    # explicitly supplied local decision instances.
    text = text.replace('noncomputable section\n',
        'noncomputable section\nattribute [local instance 10] Classical.propDecidable\n', 1)
    output = directory / (stem + 'Challenge.lean')
    output.write_bytes(text.encode())
    solution_source = ROOT / source_directory / (old_stem + 'Solution.lean')
    (directory / (stem + 'Solution.lean')).write_bytes(solution_source.read_bytes())
    config = source_config
    config.update(challenge_module=stem + 'Challenge', solution_module=stem + 'Solution')
    (directory / 'comparator.json').write_bytes((json.dumps(config, indent=2) + '\n').encode())
    report = read(ROOT / source_directory / 'BUILD_REPORT.json')
    report.update(lines=len(text.splitlines()), bytes=len(text.encode()),
        sha256=hashlib.sha256(text.encode()).hexdigest(),
        invocation=dict(profile=profile, challenge=stem + 'Challenge', solution=stem + 'Solution'),
        proof_slot_reprinting=dict(declarations=changed,
            no_declarations_deleted=True, nonproof_computation_erased=False,
            native_values_definitionally_equal=True),
        within_Challenge_caps=len(text.splitlines()) <= 1000 and len(text.encode()) <= 102400,
        standalone_and_type_receipt_comparison_pass=False,
        official_Comparator_Lean_NanoDa_pass=False,
        inputs={**report['inputs'],
            source.relative_to(ROOT).as_posix(): hashlib.sha256(source.read_bytes()).hexdigest(),
            'PROOF_SLOT_REPRINTS.json': hashlib.sha256(diagnostic_path.read_bytes()).hexdigest(),
            Path(__file__).name: hashlib.sha256(Path(__file__).read_bytes()).hexdigest()})
    (directory / 'BUILD_REPORT.json').write_bytes((json.dumps(report, indent=2) + '\n').encode())
    inspector = ('module\npublic meta import DeclarationBinderAudit\n'
        'public meta import RegisteredChallengeAudit\nimport all ' + stem + 'Challenge\n'
        'set_option maxHeartbeats 0\n\n#audit_declaration_binders [\n' +
        ',\n'.join('  ' + name for name in report['declarations']) +
        '\n] to "proof_slots_' + profile + '_binders.json"\n\n'
        '#audit_registered ' + stem + 'Challenge using [\n' +
        ',\n'.join('  ' + name for name in config['definition_names']) +
        '\n] to "proof_slots_' + profile + '_data.json"\n')
    (ROOT / ('Inspect' + stem + '.lean')).write_bytes(inspector.encode())
    print(json.dumps({key: report[key] for key in ('lines', 'bytes', 'within_Challenge_caps')}, indent=2))
    print('Proof-only source reductions:', sum(row['lines_saved'] for row in changed),
          'lines in', len(changed), 'definitions')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', choices=PROFILES)
    build(parser.parse_args().profile)
