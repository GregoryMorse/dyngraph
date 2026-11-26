"""Render self-contained native signatures instead of repeated section scopes.

Every declaration body and field remains intact. Only implicit parameters
introduced by its original section context become explicit source binders,
in the order reported by the native kernel. This is not blank-line removal
or theorem-scope reduction. Frozen builders and candidates are unchanged.
"""
from pathlib import Path
import argparse
import contextlib
import hashlib
import io
import json
import re
import runpy
import sys
import textwrap

ROOT = Path(__file__).resolve().parent
PROFILES = {
    'linked': ('linked_recurrence/PORT_DEPENDENCIES.json', 'ExplicitElection', 'LinkedRecurrenceRoot'),
    'core': ('core_recurrence/PORT_DEPENDENCIES.json', 'CoreElection', 'RecurrenceProducerPorts'),
    'kernel': ('candidate_kernel/PORT_DEPENDENCIES.json', 'KernelElection', 'GroupedKernelPort'),
    'structure': ('registry_scope_evidence/STRUCTURE_PORT_DEPENDENCIES.json',
                  'ExplicitStructure', 'RegistryScopeSolutionRoot'),
    'principal_structure': ('structure_principal/PORT_DEPENDENCIES.json',
                            'PublicationStructure', 'PublicationStructurePackages'),
    'structural_ports': ('structural_ports/PORT_DEPENDENCIES.json',
                         'StructuralPorts', 'StructuralDataPackages'),
}

# Keep the literal computational projections of these records. Besides being
# clearer to readers, they preserve Lean's normal definition-height metadata
# in downstream definitions. Only proof fields are open; their complete total
# data specifications remain explicit principal clauses. These are not dummy
# dependencies or a change to the official comparison rules.
STRUCTURAL_RECORD_BODIES = {
    'ReducibleFlow.Formal.finListing':
        '⟨List.finRange n, by sorry, by sorry⟩',
    'ReducibleFlow.Formal.permutationOrbitSetoid':
        '⟨SamePermutationOrbit permutation, by sorry⟩',
    'ReducibleFlow.Formal.sigmaListing':
        '⟨listSigma first.elements (fun a => (second a).elements),\n'
        '    by sorry, by sorry⟩',
}


def first_binder(text, name):
    start = re.search(r'\b' + re.escape(name) + r'(?=[\s(:{])', text)
    assert start, name
    tail = text[start.end():].lstrip()
    if tail.startswith('['):
        content = tail[1:tail.index(']')]
        if ':' not in content:
            return '@instance:' + content.split()[0]
    # A binder immediately following the declaration name is a source
    # parameter. Initial forall/implicit-arrow binders after ':' are already
    # in the stated result type and must not be added a second time.
    if tail.startswith(':') and not tail.startswith(':='):
        tail = tail[1:].lstrip()
        if tail.startswith(('∀ ', 'forall ')):
            tail = re.sub(r'^(?:∀|forall)\s+', '', tail)
        elif not tail.startswith(('{', '⦃', '[')):
            return None
    hit = re.match(r'(?:[({\[⦃]\s*)?([\w.\']+)', tail)
    return hit[1] if hit and hit[1] not in {'where', 'extends', 'deriving'} else None


def parameter_prefix(declaration, native, short):
    first = first_binder(declaration['text'], short)
    parameters = native['parameters']
    if first is not None:
        if first.startswith('@instance:'):
            head = first.removeprefix('@instance:')
            matches = [i for i, row in enumerate(parameters) if row['flavor'] == 'instance'
                       and re.split(r'[.{\s]', row['type'])[0] == head]
        else:
            matches = [i for i, row in enumerate(parameters) if row['name'] == first]
        assert matches, (short, first, parameters)
        return parameters[:matches[0]]
    if declaration['kind'] in ('structure', 'inductive', 'class'):
        return parameters
    context = declaration['context']
    names = set(re.findall(r"[({⦃]\s*([\w'\s]+?)\s*:", context))
    names = {name for group in names for name in group.split()}
    prefix = []
    for row in parameters:
        if row['name'] in names or row['flavor'] == 'instance' and '[' in context:
            prefix.append(row)
        else:
            break
    return prefix


def binder(row):
    name = row['name']
    if row['flavor'] == 'instance':
        # Anonymous source instances have hygienic native names and no source
        # identifier to preserve. Their exact type and position are retained.
        return '[' + row['type'] + ']'
    assert re.fullmatch(r'[A-Za-z_][\w\']*', name), name
    wrappers = {'explicit': ('(', ')'), 'implicit': ('{', '}'), 'strictImplicit': ('⦃', '⦄')}
    left, right = wrappers[row['flavor']]
    return left + name + ' : ' + row['type'] + right


def render_declaration(name, declaration, native, named_ports, record_bodies=None):
    short = name.removeprefix('ReducibleFlow.Formal.').removeprefix('ReducibleFlow.Statement.')
    value = declaration['text']
    prefix = parameter_prefix(declaration, native, short)
    if name in named_ports:
        assignment = value.index(':=')
        structure_body = re.search(r'\bwhere\b', value[:assignment])
        end = structure_body.start() if structure_body else assignment
        body = (record_bodies or {}).get(name)
        value = value[:end].rstrip() + (' := by sorry\n' if body is None else ' :=\n  ' + body + '\n')
    if not prefix:
        return value, 0
    hit = re.search(r'\b' + re.escape(short) + r'(?=[\s(:{])', value)
    head, tail = value[:hit.end()], value[hit.end():]
    groups = [binder(row) for row in prefix]
    line = head
    output = []
    for group in groups:
        if '\n' not in group and len(line + ' ' + group) <= 100:
            line += ' ' + group
        else:
            output.append(line)
            line = '    ' + group
    # Retain the original mathematical argument/type layout verbatim, with
    # one continuation for a nonempty argument list.
    output.append(line)
    return '\n'.join(output) + '\n    ' + tail.lstrip(), len(prefix)


def build(profile):
    relative, stem, proof = PROFILES[profile]
    directory = ROOT / ('explicit_' + profile)
    directory.mkdir(exist_ok=True)
    original = ROOT / relative
    previous_args = sys.argv
    sys.argv = [str(ROOT / 'build_mathematical_interface.py'), '--formal', str(ROOT.parent.parent),
        '--report', str(original), '--output', str(directory), '--challenge', stem + 'Challenge',
        '--solution', stem + 'Solution', '--proof-module', proof]
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            environment = runpy.run_path(str(ROOT / 'build_mathematical_interface.py'), run_name='__main__')
    finally:
        sys.argv = previous_args
    selected = environment['selected']
    dependencies = environment['dependencies']
    # Reuse the already-elaborated structural statement's proof-only slots.
    # The native source has proof terms referring to helpers not needed in
    # the statement/data closure. No computational body is opened or removed.
    frozen = ROOT / 'registry_structure/RegistryStructureChallenge.lean'
    if profile == 'structure':
        frozen_text = frozen.read_text(encoding='utf-8')
        for namespace in ('Formal', 'Statement'):
            begin = frozen_text.index('namespace ReducibleFlow.' + namespace)
            end = frozen_text.index('end ReducibleFlow.' + namespace, begin)
            parsed = environment['declarations'](frozen_text[begin:end] +
                'end ReducibleFlow.' + namespace + '\n')
            for name in selected:
                prefix = 'ReducibleFlow.' + namespace + '.'
                if name.startswith(prefix):
                    short = name.removeprefix(prefix)
                    assert short in parsed, name
                    selected[name] = parsed[short]
    native = json.loads((ROOT / 'NATIVE_DECLARATION_BINDERS.json').read_text(encoding='utf-8'))
    rows = {row['name']: row for row in native['declarations']}
    if profile == 'kernel':
        extra = json.loads((ROOT / 'KERNEL_PORT_BINDERS.json').read_text(encoding='utf-8'))
        for row in extra['declarations']:
            assert row['name'] not in rows
            rows[row['name']] = row
    if profile in ('principal_structure', 'structural_ports'):
        extra = json.loads((ROOT / 'PUBLICATION_STRUCTURE_BINDERS.json').read_text(encoding='utf-8'))
        for row in extra['declarations']:
            assert row['name'] not in rows
            rows[row['name']] = row
    if profile == 'structural_ports':
        extra = json.loads((ROOT / 'STRUCTURAL_DATA_BINDERS.json').read_text(encoding='utf-8'))
        for row in extra['declarations']:
            assert row['name'] not in rows
            rows[row['name']] = row
    assert set(selected) <= rows.keys()
    universes = sorted({name for decl in selected for name in rows[decl]['universe_parameters']})
    assert all(re.fullmatch(r'[A-Za-z_][\w\']*', name) for name in universes)
    config = json.loads((directory / 'comparator.json').read_text())
    structural = profile in ('structure', 'principal_structure', 'structural_ports')
    ports = set() if structural else {
        'ReducibleFlow.Statement.cOrdinaryPrimitive', 'ReducibleFlow.Statement.bareEveryWordFraction'}
    if profile in ('core', 'kernel'):
        ports |= {'ReducibleFlow.Statement.groupedHeaderMass',
                  'ReducibleFlow.Statement.closedTwoHeaderMass', 'ReducibleFlow.Statement.closedFanTotal'}
    if profile == 'kernel':
        ports.add('ReducibleFlow.Statement.groupedMassKernel')
    if profile == 'structural_ports':
        boundary = json.loads((ROOT / 'STRUCTURAL_DATA_PORTS.json').read_text(encoding='utf-8'))
        ports = {binding['implementation'] for binding in boundary['bindings']}
    config['definition_names'] = sorted(ports)
    imports = ('module\npublic import Mathlib.SetTheory.Cardinal.Finite\n'
        'public import Mathlib.Data.Nat.Choose.Sum\n' +
        ('public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic\n' if not structural else '') +
        'public import Init.GrindInstances.Ring.Fin\n' +
        ('public meta import Lean\nimport all Lean.Meta.Match.Match\n' if profile == 'structural_ports' else '') + '\n'
        '/-! Independent statement with native-order, self-contained parameters.\n'
        'No mathematical declaration or computed body is omitted. -/\n'
        '@[expose] public section\nnoncomputable section\n'
        'universe ' + ' '.join(universes) + '\n\n')
    chunks = [imports]
    emitted = set()
    parameter_counts = {}
    for namespace in ('Formal', 'Statement'):
        if namespace == 'Formal':
            chunks.append('section NativeArithmeticInstances\n'
                'attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat\n')
        chunks.append('namespace ReducibleFlow.' + namespace + '\nopen Classical\n')
        if namespace == 'Statement':
            chunks.append('open ReducibleFlow.Formal\nopen scoped BigOperators\n')
        pending = [name for name in selected if name.startswith('ReducibleFlow.' + namespace + '.')]
        while any(name not in emitted for name in pending):
            ready = [name for name in pending if name not in emitted and dependencies[name] <= emitted]
            assert ready
            name = ready[0]
            if profile == 'structural_ports' and name in {
                    'ReducibleFlow.Statement.sShift', 'ReducibleFlow.Statement.sQuotient'}:
                chunks.append('\n-- Preserve the original module boundary for matcher memoization only.\n'
                    'run_elab Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState env {}\n')
            text, count = render_declaration(name, selected[name], rows[name], ports,
                STRUCTURAL_RECORD_BODIES if profile == 'structural_ports' else None)
            chunks.append('\n' + text.rstrip() + '\n')
            parameter_counts[name] = count
            if name.endswith(('.gamma_choice_finite', '.gamma_label_iso_finite', '.cycle_partition_finite')):
                chunks.append('\nattribute [local instance] ' + name.rsplit('.', 1)[1] + '\n')
            emitted.add(name)
        chunks.append('\nend ReducibleFlow.' + namespace + '\n\n')
        if namespace == 'Formal':
            chunks.append('end NativeArithmeticInstances\n\n')
    text = ''.join(chunks).rstrip() + '\n'
    if profile == 'structural_ports':
        text = re.sub(r'→(?=[A-Za-z_])', '→ ', text)
        text = text.replace('No mathematical declaration or computed body is omitted.',
            'All mathematical clauses remain; eight data values have explicit total specifications.')
    challenge = directory / (stem + 'Challenge.lean')
    challenge.write_bytes(text.encode('utf-8'))
    (directory / 'comparator.json').write_bytes((json.dumps(config, indent=2) + '\n').encode())
    report = json.loads((directory / 'BUILD_REPORT.json').read_text())
    report.update(lines=len(text.splitlines()), bytes=len(text.encode()),
        sha256=hashlib.sha256(text.encode()).hexdigest(),
        self_contained_parameters_from_native_kernel=True,
        explicit_context_parameter_counts=parameter_counts,
        named_implementation_ports=sorted(ports),
        mathematical_declarations_or_bodies_removed=False,
        within_Challenge_caps=len(text.splitlines()) <= 1000 and len(text.encode()) <= 102400,
        standalone_and_type_receipt_comparison_pass=False,
        official_Comparator_Lean_NanoDa_pass=False,
        inputs={**report['inputs'], Path(__file__).name: hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'NATIVE_DECLARATION_BINDERS.json': hashlib.sha256((ROOT / 'NATIVE_DECLARATION_BINDERS.json').read_bytes()).hexdigest()})
    if profile == 'structure':
        report['inputs']['registry_structure/RegistryStructureChallenge.lean'] = hashlib.sha256(frozen.read_bytes()).hexdigest()
    if profile == 'structural_ports':
        report.pop('mathematical_declarations_or_bodies_removed')
        report['unregistered_computational_bodies_removed'] = False
        report['registered_values_have_explicit_principal_characterizations'] = sorted(ports)
    (directory / 'BUILD_REPORT.json').write_bytes((json.dumps(report, indent=2) + '\n').encode())
    print(json.dumps({key: report[key] for key in ('lines', 'bytes', 'within_Challenge_caps')}, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', choices=PROFILES)
    build(parser.parse_args().profile)
