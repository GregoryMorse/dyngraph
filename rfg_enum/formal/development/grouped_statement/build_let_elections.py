"""Prototype one mathematical theorem with a local, explicit arithmetic legend.

This is a different interface, not a formatting edit of a passing entry.
The six old ports are retained. Gamma and the paired SCC programs are given
total defining equations in the principal theorem; their uniqueness remains
a separate required gate. No candidate from this builder is release evidence.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.machinery
import importlib.util
import json
import re
import runpy
import sys
import textwrap

from build_explicit_interface import render_declaration
from prune_proof_slot_helpers import spans

ROOT = Path(__file__).resolve().parent
FORMAL = ROOT.parent.parent
OUT = ROOT / 'let_elections'
PREFIXES = ('ReducibleFlow.Formal.', 'ReducibleFlow.Statement.')
F = PREFIXES[0]
S = PREFIXES[1]
RECURSIVE = {S + name for name in ('gammaCompiler', 'electionSourceFunctional', 'electionAssemblyFunctional')}
ALIASES = {'LabelIso.product': 'labelProduct'}
# Keep cheap local certificates explicit: making TC search rediscover them
# through a long local legend was not a viable resource optimization.
INFERABLE_FINITE = set()


def read(name):
    return json.loads((ROOT / name).read_text(encoding='utf-8'))


def tail(name):
    return next(name.removeprefix(prefix) for prefix in PREFIXES if name.startswith(prefix))


def source_parser():
    # Reuse the established masked-source parser, with its original options,
    # without executing a builder or changing any of its existing outputs.
    path = ROOT / 'build_mathematical_interface.py'
    source = path.read_text(encoding='utf-8')
    begin, end = source.index('pattern = re.compile('), source.index('\ninputs = ')
    loader = importlib.machinery.SourceFileLoader('let_port_syntax',
        str(FORMAL / 'evidence/migration/prepare_port.py.txt'))
    spec = importlib.util.spec_from_loader(loader.name, loader)
    syntax = importlib.util.module_from_spec(spec)
    loader.exec_module(syntax)
    namespace = dict(re=re, syntax=syntax)
    exec(compile(source[begin:end], str(path), 'exec'), namespace)
    return namespace['declarations']


def conjoin(types):
    return ' ∧\n'.join('(' + value.strip() + ')' for value in types)


def fields(text):
    before, body = text.split('where', 1)
    matches = list(re.finditer(r'(?m)^  (\w+)\s*:', body))
    assert matches, text
    result = []
    for i, match in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else len(body)
        result.append((match[1], body[match.end():end].strip()))
    return before.rstrip(), result


def signature_parts(statement, short):
    value = re.sub(r'^(?:theorem|instance)\s+' + re.escape(short), '', statement).strip()
    assignment = list(re.finditer(r':=\s*by\s+sorry\b', value))
    assert assignment, short
    value = value[:assignment[-1].start()].strip()
    depth = 0
    for index, char in enumerate(value):
        if char in '({[':
            depth += 1
        elif char in ')}]':
            depth -= 1
        elif char == ':' and depth == 0:
            return value[:index].strip(), value[index + 1:].strip()
    raise AssertionError(('No result type', short))


def localize(text):
    for old, new in ALIASES.items():
        text = text.replace(old, new)
    text = text.replace('action.product action', 'labelProduct action action')
    text = re.sub(r'Type [uv wz](?!\w)', 'Type', text)
    text = re.sub(r'Finite\.\{[uvwz] \+ 1\}', 'Finite', text)
    text = re.sub(r'^(?:noncomputable )?(?:def|abbrev)\b', 'let', text)
    text = re.sub(r'^instance\b', 'letI', text)
    text = re.sub(r'^theorem\b', 'let', text)
    if re.search(r'\bwhere\s*\n', text):
        head, body = re.split(r'\bwhere\s*\n', text, maxsplit=1)
        text = head.rstrip() + ' := {\n' + body.rstrip() + '\n}'
    if re.match(r'let (?:gamma_choice_finite|cycle_partition_finite)\b', text):
        text = text.replace('let ', 'letI ', 1)
    return text


def delimit(value):
    """Make each local value's end explicit, including tactic-valued proofs."""
    if ':=' not in value:
        first = re.search(r'\s+\|', value)
        assert first, value
        value = value[:first.start()].rstrip() + ' := fun\n' + value[first.start():]
    head, body = value.split(':=', 1)
    # Preserve all original RHS line breaks. Parentheses delimit values;
    # joining their source lines is not an acceptable route to the cap.
    return head.rstrip() + ' := (' + body.rstrip() + ');'


def prepare():
    current = (ROOT / 'principal_core/PrincipalCoreChallenge.lean').read_text(encoding='utf-8')
    chunks = spans(current)
    boundary = read('candidate_kernel/PORT_DEPENDENCIES.json')
    rows = {row['name']: row for row in boundary['declarations']}
    binder_rows = {row['name']: row for name in ('NATIVE_DECLARATION_BINDERS.json', 'KERNEL_PORT_BINDERS.json')
                   for row in read(name)['declarations']}
    parser = source_parser()
    source_modules = {}
    native = {}
    for name in chunks:
        if name not in rows:
            paths = read('principal_core/BUILD_REPORT.json')['inputs']
            candidates = [next(path for path in (ROOT / path, FORMAL / path) if path.is_file())
                          for path in paths if path.endswith('.lean')]
            found = None
            for path in candidates:
                module = path.stem
                if module not in source_modules:
                    source_modules[module] = parser(path.read_text(encoding='utf-8'))
                if tail(name) in source_modules[module]:
                    found = module
                    break
            assert found, name
            rows[name] = dict(source_module=found, dependencies=[])
        module = rows[name]['source_module']
        if module not in source_modules:
            path = ROOT / (module + '.lean')
            if not path.is_file():
                path = FORMAL / (module + '.lean')
            source_modules[module] = parser(path.read_text(encoding='utf-8'))
        declaration = source_modules[module][tail(name)]
        native[name] = render_declaration(name, declaration, binder_rows[name], set())[0].strip()
    # These polymorphic arithmetic operators also range over Type 1 sets of
    # partitions, so they remain genuine shared definitions rather than local
    # monomorphic abbreviations. All inductive/record data carriers stay public.
    roots = {name for name, (_, _, value) in chunks.items()
             if re.match(r'^(?:structure|inductive|class) ', value) and name.startswith(F)}
    roots |= {S + name for name in ('populationSum', 'populationProduct', 'GammaNode',
                                   'GammaEarlier', 'KeyObservation', 'ElectionStock')}
    roots |= {F + name for name in ('uniqueMassValues', 'Factorial', 'Binomial',
        'uniqueTermKeys', 'standaloneUnlabeledCounterSubsets', 'electionT2EqSourceBlockPayloadLoop')}
    dependencies = {name: set() for name in chunks}
    for name, row in rows.items():
        owner = name
        while owner not in chunks and '.' in owner:
            owner = owner.rsplit('.', 1)[0]
        if owner in chunks:
            for child in row['dependencies']:
                while child not in chunks and '.' in child:
                    child = child.rsplit('.', 1)[0]
                if child in chunks and child != owner:
                    dependencies[owner].add(child)
    public = set()

    def visit(name):
        if name not in public:
            public.add(name)
            for child in dependencies[name]:
                visit(child)
    for name in roots:
        visit(name)
    old_ports = set(read('principal_core/comparator.json')['definition_names'])
    public |= old_ports | {S + 'gammaCompiler'}
    assert not public & {S + 'recurrence_core_package'}
    specs = {name: fields(chunks[name][2]) for name in chunks
             if name.startswith(S) and chunks[name][2].startswith('structure ')}
    selected = [name for name in chunks if name not in public | RECURSIVE and name not in specs
                and name != S + 'recurrence_core_package']
    return chunks, native, dependencies, public, old_ports, specs, selected


def build():
    OUT.mkdir(exist_ok=True)
    chunks, native, dependencies, public, old_ports, specs, selected = prepare()
    # Existing independent proof sources remain frozen. This new native type
    # is proved against them, never imported from the Challenge.
    header = ('module\npublic import Mathlib.SetTheory.Cardinal.Finite\n'
        'public import Mathlib.Data.Nat.Choose.Sum\n'
        'public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic\n'
        'public import Init.GrindInstances.Ring.Fin\n\n'
        '/-! A complete local mathematical legend and one conjunction of claims.\n'
        'No arithmetic body is hidden by a notation or project import. -/\n'
        '@[expose] public section\nnoncomputable section\n'
        'attribute [local instance 10] Classical.propDecidable\n'
        'set_option maxHeartbeats 0\n'
        'set_option autoImplicit false\n'
        'universe u v w z\n\n')
    challenge = [header]
    for namespace in ('Formal', 'Statement'):
        challenge += [f'namespace ReducibleFlow.{namespace}\nopen Classical\n']
        if namespace == 'Formal':
            challenge += ['attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat\n']
        else:
            challenge += ['open ReducibleFlow.Formal\nopen scoped BigOperators\n']
        for name in chunks:
            if name.startswith('ReducibleFlow.' + namespace + '.') and name in public:
                value = chunks[name][2].strip()
                if name == S + 'gammaCompiler':
                    value = 'def gammaCompiler (word : List GammaNode) : Int := by sorry'
                challenge += ['\n' + value + '\n']
        if namespace == 'Statement':
            challenge += ['\n/-- Both SCC recursions, with their full functional inputs. -/\n'
                'def electionSCCPrograms :\n'
                '    ((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock) ×\n'
                '    ((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock) := by sorry\n']
        challenge += [f'\nend ReducibleFlow.{namespace}\n\n']
    types = {}
    for side in ('challenge', 'native'):
        legend = []
        extra_roots = [name for name in read('principal_core/BUILD_REPORT.json')['principal_roots_preserved']
                       if name != S + 'recurrence_core_package']
        for name in chunks:
            if name not in selected and name not in specs:
                continue
            if name == S + 'recurrence_core_package' or name == S + 'RecurrenceCoreSpecification':
                continue
            if name in extra_roots:
                continue
            if tail(name) in INFERABLE_FINITE:
                continue
            value = chunks[name][2].strip() if side == 'challenge' else native[name]
            if side == 'native' and re.match(r'^(theorem|instance) ', value):
                assignment = list(re.finditer(r':=\s*by\s+sorry\b', value))[-1]
                proof = ('by infer_instance' if value.startswith('instance ') else
                         'by first | exact ' + name + ' | apply ' + name + ' <;> assumption')
                value = value[:assignment.start()] + ':= ' + proof
            if name in specs:
                before, field_rows = specs[name]
                value = re.sub(r'^structure ', 'let ', before)
                value += ' :=\n' + textwrap.indent(conjoin([text for _, text in field_rows]), '  ')
            value = localize(value)
            legend.append(delimit(value))
            if name == S + 'electionSourceStep':
                legend.append(delimit('let electionSourceFunctional := electionSCCPrograms.1'))
            if name == S + 'electionAssemblyStep':
                legend.append(delimit('let electionAssemblyFunctional := electionSCCPrograms.2'))
        main = [text for _, text in specs[S + 'RecurrenceCoreSpecification'][1]]
        # Extra root statements stay explicit, rather than disappearing into
        # the support audit when the local legend has no public helper names.
        for name in extra_roots:
            arguments, statement = signature_parts(chunks[name][2].strip(), tail(name))
            if arguments:
                statement = '∀ ' + arguments + ', ' + statement
            main.append(statement)
        main += [
            '∀ ordinary valid word observe, electionSCCPrograms.1 ordinary valid word observe =\n'
            '  electionSourceStep ordinary valid (fun child observation =>\n'
            '    if smaller : child.sum < word.sum then electionSCCPrograms.1 ordinary valid child observation else 0) word observe',
            '∀ ordinary valid word observe, electionSCCPrograms.2 ordinary valid word observe =\n'
            '  electionAssemblyStep (electionSCCPrograms.1 ordinary valid) (fun child observation =>\n'
            '    if smaller : child.sum < word.sum then electionSCCPrograms.2 ordinary valid child observation else 0) word observe']
        types[side] = '\n'.join(textwrap.indent(value, '  ') for value in legend) + '\n' + textwrap.indent(conjoin(main), '  ')
    final = ''.join(challenge) + ('namespace ReducibleFlow.Statement\n'
        'open ReducibleFlow.Formal Classical\nopen scoped BigOperators\n\n'
        'theorem let_elections_package : show Prop from\n' + types['challenge'] + ' := by sorry\n\n'
        'end ReducibleFlow.Statement\n')
    final = re.sub(r'→(?=[A-Za-z_])', '→ ', final)
    (OUT / 'LetElectionChallenge.lean').write_bytes(final.encode())
    clauses = specs[S + 'RecurrenceCoreSpecification'][1]
    proof_terms = []
    for field, statement in clauses:
        original = 'recurrence_core_package.' + field
        if field == 'labeledElections':
            names = [name for name, _ in specs[S + 'ElectionSpecification'][1]]
            proof_terms.append('by\n  intro mode\n  obtain ⟨B, D, h⟩ := ' + original + ' mode\n'
                '  exact ⟨B, D, ' + ', '.join('h.' + name for name in names) + '⟩')
        elif S + statement.strip() in specs:
            names = [name for name, _ in specs[S + statement.strip()][1]]
            proof_terms.append('⟨' + ', '.join(original + '.' + name for name in names) + '⟩')
        else:
            proof_terms.append(original)
    proof_terms += [name for name in extra_roots]
    proof_terms += [
        'by\n  intro ordinary valid word observe\n'
        '  change electionSourceFunctional ordinary valid word observe = _\n'
        '  conv_lhs => rw [electionSourceFunctional]\n  rfl',
        'by\n  intro ordinary valid word observe\n'
        '  change electionAssemblyFunctional ordinary valid word observe = _\n'
        '  conv_lhs => rw [electionAssemblyFunctional]\n  rfl']
    proof = 'by\n  dsimp only\n  exact ⟨\n' + ',\n'.join(textwrap.indent(term, '    ') for term in proof_terms) + '\n  ⟩\n'
    native_type = ('module\npublic import RecurrencePortLinks\n\n'
        '@[expose] public section\nnoncomputable section\n'
        'attribute [local instance 10] Classical.propDecidable\n'
        'set_option maxHeartbeats 0\n'
        'set_option autoImplicit false\n'
        'namespace ReducibleFlow.Statement\nopen ReducibleFlow.Formal Classical\n'
        'open scoped BigOperators\nuniverse u v w z\n\n'
        'def electionSCCPrograms :\n'
        '    ((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock) ×\n'
        '    ((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock) :=\n'
        '  ⟨electionSourceFunctional, electionAssemblyFunctional⟩\n\n'
        'theorem let_elections_package : show Prop from\n' + types['native'] +
        ' := ' + proof + '\nend ReducibleFlow.Statement\n')
    native_type = re.sub(r'→(?=[A-Za-z_])', '→ ', native_type)
    # It is only a draft until its proof, typed complete specifications and
    # unchanged official comparison/kernel gates have actually passed.
    (OUT / 'LetElectionNativeDraft.lean').write_bytes(native_type.encode())
    report = dict(prototype=True, principal_claims_closed=False, numerical_ports_unique=False,
        official_Comparator_pass=False, lines=len(final.splitlines()), bytes=len(final.encode()),
        within_caps=len(final.splitlines()) <= 1000 and len(final.encode()) <= 102400,
        sha256=hashlib.sha256(final.encode()).hexdigest(), public_declarations=sorted(public),
        local_definitions=selected, original_principal_clauses=20,
        concrete_SCC_and_Gamma_total_equations_exposed=True,
        final_family_corollaries_added=False)
    (OUT / 'PROTOTYPE.json').write_bytes((json.dumps(report, indent=2) + '\n').encode())
    print(json.dumps({key: report[key] for key in ('lines', 'bytes', 'within_caps')}, indent=2))


if __name__ == '__main__':
    build()
