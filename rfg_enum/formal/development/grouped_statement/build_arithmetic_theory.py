"""An explicit equation-carrying arithmetic record, not an opaque legend.

All graph/carrier types stay transparent. Scalar fields carry their full
pointwise equations (or the already-proved total unique program equations).
Principal mathematical assertions become proof fields of the same record.
The native witness is built from the unchanged verified implementations.
Normal-form and self-core claims are measured separately for the other two
entries; nothing here promotes a new partition or a registry acceptance.
"""
from pathlib import Path
import hashlib
import json
import re
import textwrap

from build_let_elections import fields, signature_parts, source_parser
from compose_kernel_ports import compose
from measure_signature_layout import layout
from prune_proof_slot_helpers import spans
from build_explicit_interface import render_declaration

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'arithmetic_theory'
S, F = 'ReducibleFlow.Statement.', 'ReducibleFlow.Formal.'
REC_PROGRAMS = {S + name for name in ('gammaCompiler', 'electionSourceFunctional', 'electionAssemblyFunctional')}


def vertex_universe(text):
    # Every retained principal graph/count contract quantifies Type-0 finite
    # carriers (equivalently Fin n for arbitrary n). A record cannot contain
    # a universe-polymorphic field: instantiate these arithmetic operations
    # at that same universe. Generic carrier/listing/sum operations stay
    # genuinely polymorphic public definitions, never opaque type fields.
    text = re.sub(r'\bType [uv wz](?!\w)', 'Type', text)
    return re.sub(r'Finite\.\{[uvwz] \+ 1\}', 'Finite', text)


def definition(source):
    head = re.match(r'^(?:noncomputable )?(?:def|abbrev)\s+([^\s({:]+)', source)
    if not head:
        return None
    tail = source[head.end():]
    depth, colon, assignment = 0, None, None
    for i, char in enumerate(tail):
        if char in '({[':
            depth += 1
        elif char in ')}]':
            depth -= 1
        elif depth == 0 and tail[i:i+2] == ':=':
            assignment = i
            break
        elif char == ':' and depth == 0 and colon is None:
            colon = i
    if colon is None:
        return None
    if assignment is None:
        case = re.search(r'(?m)^\s*\|', tail[colon+1:])
        if not case:
            return None
        assignment = colon + 1 + case.start()
        result = tail[colon+1:assignment].strip()
        body = 'fun\n' + tail[assignment:].strip()
    else:
        result = tail[colon+1:assignment].strip()
        body = tail[assignment+2:].strip()
    return dict(name=head[1], binders=tail[:colon].strip(), result=result, body=body)


def binder_groups(source):
    output = []
    while source.strip():
        source = source.lstrip()
        opener = source[0]
        assert opener in '({[', source
        closer = {'(': ')', '{': '}', '[': ']'}[opener]
        depth = 0
        for end, char in enumerate(source):
            if char == opener:
                depth += 1
            elif char == closer:
                depth -= 1
                if depth == 0:
                    break
        content = source[1:end]
        if ':' in content:
            names, kind = content.split(':', 1)
            names = names.split()
        else:
            assert opener == '[', source
            names, kind = ['fieldInstance' + str(len(output))], content
            content = names[0] + ' : ' + kind
        output.append((opener + content + closer, names, opener))
        source = source[end+1:]
    return output


def main():
    OUT.mkdir(exist_ok=True)
    source = (ROOT / 'family_elections/FamilyElectionChallenge.lean').read_text(encoding='utf-8')
    chunks = spans(source)
    # Proof-erased printing is not a literal definition transport: a record's
    # proof fields and the resulting declaration metadata are still compared
    # by the official checker. Restore the original, readable source for the
    # proof-bearing carrier constructors, together with their explicit lemma
    # prerequisites. These are not additional data holes.
    parser = source_parser()
    literal = parser((ROOT / 'registry_statistics/RegistryStatisticsChallenge.lean').read_text(encoding='utf-8'))
    native_binders = {row['name']: row for row in json.loads(
        (ROOT / 'NATIVE_DECLARATION_BINDERS.json').read_text(encoding='utf-8'))['declarations']}
    constructors = {
        F + name for name in ('subtypeVertices', 'quotientListing',
            'subtypeListing', 'standaloneUnlabeledWordProfile', 'cyclePartitionNumericProfile')}
    constructors.add(S + 'orbitProfile')
    for short_name, declaration in literal.items():
        name = (S if short_name == 'orbitProfile' or short_name.startswith('orbit_multiplicity_') else F) + short_name
        if name not in native_binders:
            continue
        if name in constructors or name not in chunks:
            value, _ = render_declaration(name, declaration, native_binders[name], set())
            chunks[name] = (0, 0, value)
    special = compose()['bindings']
    specs = {}
    for file in ('LinkedProducerBindings.lean', 'RecurrenceProducerPorts.lean', 'GroupedKernelPort.lean'):
        specs.update(parser((ROOT / file).read_text(encoding='utf-8')))
    special = {row['implementation']: dict(row) for row in special}
    for name, row in special.items():
        spec = definition(specs[row['specification'].removeprefix(S)]['text'])
        assert spec
        row['body'] = re.sub(r'\bcandidate\b', 'program', spec['body'])
    contract_source = parser((ROOT / 'UnifiedRecurrenceModels.lean').read_text(encoding='utf-8'))
    principal = dict(fields(contract_source['UnifiedRecurrenceSpecification']['text'])[1])
    principal.pop('normalForm')
    nested = {name: fields(value[2].strip())[1] for name, value in chunks.items()
              if name.startswith(S) and value[2].startswith('structure ') and
              name.endswith('Specification')}
    old = json.loads((ROOT / 'principal_core/BUILD_REPORT.json').read_text())
    extra = [name for name in old['principal_roots_preserved'] if name != S + 'recurrence_core_package']
    claims = []
    for name, statement in principal.items():
        if name in ('massCount', 'terminalCount', 'twoCount'):
            continue  # the complete equations are intrinsic program-field types
        if name == 'labeledElections':
            rows = nested[S + 'ElectionSpecification']
            formula = '∀ mode, ∃ B D : Nat → Nat → Nat → Int, ' + ' ∧\n'.join('(' + value + ')' for _, value in rows)
            proof = ('by\n  intro mode\n  obtain ⟨B, D, h⟩ := unified_recurrence_package.labeledElections mode\n'
                     '  exact ⟨B, D, ' + ', '.join('h.' + key for key, _ in rows) + '⟩')
            claims.append((name, formula, proof))
        elif S + statement.strip() in nested:
            for field, formula in nested[S + statement.strip()]:
                if name == 'massKernel' and field == 'exact':
                    continue  # intrinsic grouped-kernel equation
                if name == 'producers' and field in ('integral', 'ordinary'):
                    continue  # intrinsic rational and ordinary-port equations
                claims.append((name + '_' + field, formula,
                               'unified_recurrence_package.' + name + '.' + field))
        elif statement.strip() == 'UnifiedGammaDeterminantSpecification':
            det = definition(parser((ROOT / 'UnifiedDeterminantModels.lean').read_text(encoding='utf-8'))[
                'UnifiedGammaDeterminantSpecification']['text'])
            claims.append((name, det['body'], 'unified_recurrence_package.determinant'))
        else:
            claims.append((name, statement, 'unified_recurrence_package.' + name))
    for name in extra:
        if name == S + 'gamma_compiler_equation':
            continue  # intrinsic total Gamma-program equation
        short = name.removeprefix(S)
        arguments, statement = signature_parts(chunks[name][2].strip(), short)
        claims.append((short, ('∀ ' + arguments + ', ' if arguments else '') + statement, '@' + name))

    short = {name: name.removeprefix(F).removeprefix(S) for name in chunks}

    def references(text):
        tokens = set(re.findall(r'[\w.]+', text))
        # Projection notation such as mem_uniqueList.mpr still depends on
        # the named theorem; its head is not a separate literal token.
        for token in tuple(tokens):
            pieces = token.split('.')
            tokens.update('.'.join(pieces[:index]) for index in range(1, len(pieces)))
        result = {name for name, tail in short.items() if name in tokens or tail in tokens}
        if any(token.endswith('.product') for token in tokens):
            result.add(F + 'LabelIso.product')
        return result

    parts = {name: definition(value[2].strip()) for name, value in chunks.items()}
    dependencies = {name: references(value[2]) - {name} for name, value in chunks.items()}
    for name, row in special.items():
        dependencies[name] = references(row['body'])
    # Compiler program reads must depend on both explicit step formulas, not
    # their own implementation bodies or termination scaffolding.
    dependencies[S + 'gammaCompiler'] = {S + 'gammaCompilerStep'}
    dependencies[S + 'electionSourceFunctional'] = {S + 'electionSourceStep', S + 'electionAssemblyStep'}
    dependencies[S + 'electionAssemblyFunctional'] = {S + 'electionSourceStep', S + 'electionAssemblyStep'}
    alive = set()
    pending = set().union(*(references(formula) for _, formula, _ in claims))
    pending.update(special)
    pending.update(REC_PROGRAMS)
    while pending:
        name = pending.pop()
        if name in alive:
            continue
        alive.add(name)
        pending.update(dependencies[name] - alive)
    finite = ('finitePartitions', 'finitePartitionBlock', 'gammaOrbitFinite',
              'finiteSomewhereGraphs', 'finiteTwoRootGraphs', 'finiteFanBlocks',
              'cycle_partition_finite')
    pending = {S + name for name in finite}
    while pending:
        name = pending.pop()
        if name in alive:
            continue
        alive.add(name)
        pending.update(dependencies[name] - alive)
    protected = {S + 'populationSum', S + 'populationProduct'}
    public = set()
    for name in alive:
        value, part = chunks[name][2].strip(), parts[name]
        if name in special or name in REC_PROGRAMS:
            continue
        if (name in protected or value.startswith(('structure ', 'inductive ', 'class ', 'instance ', 'theorem '))
                or part is None or 'sorry' in part['body'] or
                any(word in part['result'] for word in ('Type', 'Sort', 'FiniteListing', 'LabelIso', 'Setoid', 'NumericCycleProfile')) or
                re.search(r'(?:^|→)\s*(?:V|W|A|B|I|N)\s*$', part['result']) or
                short[name] in set(re.findall(r'[\w.]+', part['body']))):
            public.add(name)
    pending = list(public)
    while pending:
        name = pending.pop()
        for child in dependencies[name]:
            if child not in public:
                public.add(child)
                pending.append(child)
    assert not set(special) & public, set(special) & public
    assert not REC_PROGRAMS & public, REC_PROGRAMS & public
    selected = alive - public
    # Replace the two mutually arranged SCC programs by their already-proved
    # paired total specification; neither recursive implementation is hidden.
    pseudo = S + 'sccPrograms'
    selected -= {S + 'electionSourceFunctional', S + 'electionAssemblyFunctional'}
    selected.add(pseudo)
    dependencies[pseudo] = {S + 'electionSourceStep', S + 'electionAssemblyStep'}
    for name in selected:
        if name == pseudo:
            continue
        if dependencies[name] & {S + 'electionSourceFunctional', S + 'electionAssemblyFunctional'}:
            dependencies[name] -= {S + 'electionSourceFunctional', S + 'electionAssemblyFunctional'}
            dependencies[name].add(pseudo)
    order = []
    pending = set(selected)
    while pending:
        ready = sorted(name for name in pending if not (dependencies[name] & pending))
        assert ready, sorted(pending)
        order.extend(ready)
        pending -= set(ready)
    field_names = {name: short.get(name, 'sccPrograms') for name in order}
    field_stages = {name: index // 18 for index, name in enumerate(order)}
    stage_count = max(field_stages.values()) + 1
    current_stage = 0

    def rewrite(text):
        paths = {name: 'arithmeticPrefix.' * (current_stage - field_stages[name]) + field
                 for name, field in field_names.items() if field_stages[name] <= current_stage}
        substitutions = {}
        for name, path in paths.items():
            if name == pseudo:
                continue
            if name in special or name in REC_PROGRAMS:
                substitutions[short[name]] = '(' + path + '.val)'
                continue
            groups = binder_groups(parts[name]['binders'])
            arguments = [arg for _, names, _ in groups for arg in names]
            if not arguments:
                substitutions[short[name]] = '(' + path + '.val)'
                continue
            binders = []
            for full, names, opener in groups:
                if opener == '[':
                    binders.append(vertex_universe(full))
                elif opener == '{':
                    binders.append('{' + ' '.join(names) + '}')
                else:
                    binders.extend(names)
            substitutions[short[name]] = ('(fun ' + ' '.join(binders) + ' => (@' + path +
                ' ' + ' '.join(arguments) + ').val)')
        if pseudo in paths:
            substitutions.update({'electionSourceFunctional': '(' + paths[pseudo] + '.val.1)',
                                  'electionAssemblyFunctional': '(' + paths[pseudo] + '.val.2)'})
        # One substitution pass: inserted projection lambdas are not rewritten
        # again. Their explicit Pi elimination also avoids an expensive chain
        # of typeclass searches through dependent record-field types.
        substitutions.update({name: substitutions[short[name]] for name in paths if name != pseudo})
        pattern = r'(?<![\w.])(' + '|'.join(re.escape(key) for key in sorted(substitutions, key=len, reverse=True)) + r')(?![\w.])'
        return re.sub(pattern, lambda match: substitutions[match[1]], text)

    declarations, constructors, field_rows = [], [], []
    for name in order:
        current_stage = field_stages[name]
        field = field_names[name]
        if name == pseudo:
            type_text = ('((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock) ×\n'
                         '  ((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock)')
            equation = ('(∀ ordinary valid word observe, program.1 ordinary valid word observe =\n'
                '  electionSourceStep ordinary valid (fun child observation =>\n'
                '    if child.sum < word.sum then program.1 ordinary valid child observation else 0) word observe) ∧\n'
                '(∀ ordinary valid word observe, program.2 ordinary valid word observe =\n'
                '  electionAssemblyStep (program.1 ordinary valid) (fun child observation =>\n'
                '    if child.sum < word.sum then program.2 ordinary valid child observation else 0) word observe)')
            field_text = field + ' : {program : ' + type_text + ' //\n' + textwrap.indent(rewrite(equation), '  ') + '}'
            ctor = field + ' := ⟨electionSCCPrograms, scc_program_equations_native⟩'
            field_rows.append(dict(name=name, field=field, kind='scc_program', binders=[]))
        elif name == S + 'gammaCompiler':
            field_text = (field + ' : {program : List GammaNode → Int //\n' +
                '  ∀ word, program word = ' + rewrite('gammaCompilerStep') +
                ' word (fun next smaller => program next)}')
            ctor = field + ' := ⟨gammaCompiler, gamma_program_equation_native⟩'
            field_rows.append(dict(name=name, field=field, kind='gamma_program', binders=[]))
        elif name in special:
            part = parts[name]
            function_type = ('∀ ' + part['binders'] + ', ' if part['binders'] else '') + part['result']
            field_text = field + ' : {program : ' + function_type + ' //\n' + textwrap.indent(rewrite(special[name]['body']), '  ') + '}'
            ctor = field + ' := ⟨@' + name + ', ' + special[name]['satisfaction'] + '⟩'
            field_rows.append(dict(name=name, field=field, kind='specified_program', binders=[],
                                   uniqueness=special[name]['uniqueness']))
        else:
            part = parts[name]
            groups = binder_groups(part['binders'])
            binders = ' '.join(group[0] for group in groups)
            arguments = [arg for _, names, _ in groups for arg in names]
            field_text = field + (' ' + binders if binders else '') + ' : {value : ' + part['result'] + ' //\n'
            field_text += '  value = (' + rewrite(part['body']) + ')}'
            ctor_binders = ' '.join(group[0] for group in groups)
            equation_proof = 'rfl'
            if name in {S + 'electionOrdinaryPrimitive', S + 'gammaPhysicalCycle'}:
                # The printed Int expression can infer a Nat-valued dite
                # and cast its result. The original casts each branch.
                equation_proof = ('by\n    classical\n    unfold ' + name + '\n'
                                  '    split_ifs <;> rfl')
            ctor = field + (' ' + ctor_binders if ctor_binders else '') + ' := ⟨@' + name
            ctor += (' ' + ' '.join(arguments) if arguments else '') + ', ' + equation_proof + '⟩'
            field_rows.append(dict(name=name, field=field, kind='equation', binders=groups,
                                   arguments=arguments, constructor=ctor, equation_proof=equation_proof))
        declarations.append(textwrap.indent(vertex_universe(field_text), '  '))
        constructors.append('  ' + vertex_universe(ctor))
        field_rows[-1]['stage'] = current_stage
    data_declarations = list(declarations)
    data_constructors = list(constructors)
    declarations, constructors = [], []
    current_stage = stage_count
    # Select the original component certificates, not projections from the
    # giant legacy statistics conjunction. A projection of that opaque proof
    # exports unrelated tower/DP proofs as dependencies despite an identical
    # conclusion. This changes proof references only, never a statement.
    component_proofs = {
        'someComponents': 'geometry_package.someElection',
        'everyComponents': 'geometry_package.everyElection',
        'moments': 'moment_package', 'labeledElections': 'election_package',
        'massRecurrence': 'mass_package', 'gamma': 'gamma_physical_package',
        'determinant': 'unified_gamma_determinant_package',
        'producers': 'nativeArithmeticElectionProducer',
        'massKernel': 'grouped_mass_kernel_package',
        'massUnit': 'grouped_mass_evaluation_package.unit',
        'terminalStructure': 'terminal_package', 'terminalFans': 'fan_package',
        'twoAllLabels': 'closed_two_header_package.allLabels',
        'twoSecondMoment': 'closed_two_header_package.secondMoment',
        'twoRootRecurrence': 'protected_package',
    }
    for name, formula, proof in claims:
        declarations.append('  claim_' + name + ' : ' + rewrite(formula))
        for key, replacement in component_proofs.items():
            proof = proof.replace('unified_recurrence_package.' + key, replacement)
        assert 'unified_recurrence_package' not in proof
        constructors.append('  claim_' + name + ' := ' + proof.replace('\n', '\n  '))
    record_parts, witness_parts = [], []
    for stage in range(stage_count):
        indices = [index for index, row in enumerate(field_rows) if row['stage'] == stage]
        name = 'PublicationArithmeticData' + str(stage + 1)
        previous = ('  arithmeticPrefix : PublicationArithmeticData' + str(stage) + '\n') if stage else ''
        record_parts.append('structure ' + name + ' where\n' + previous +
                            '\n'.join(data_declarations[index] for index in indices))
        previous_witness = ('  arithmeticPrefix := nativePublicationArithmeticData' + str(stage) + '\n') if stage else ''
        witness_parts.append('def native' + name + ' : ' + name + ' where\n' + previous_witness +
                             '\n'.join(data_constructors[index] for index in indices))
    record_parts.append('structure PublicationArithmetic where\n' +
        '  arithmeticPrefix : PublicationArithmeticData' + str(stage_count) + '\n' + '\n'.join(declarations))
    record = '\n\n'.join(record_parts) + '\n'
    # Both environments compile the identical record type. Reset only Lean's
    # elaborator matcher cache at this new mathematical-module boundary.
    record_header = ('@[expose] public section\nnoncomputable section\n'
        'attribute [local instance 10] Classical.propDecidable\n'
        'set_option maxHeartbeats 2000000\nset_option maxRecDepth 5000\n'
        'universe u v w z\nnamespace ReducibleFlow.Statement\n'
        'open ReducibleFlow.Formal Classical\nopen scoped BigOperators\n'
        'attribute [local instance] cycle_partition_finite finiteTerminalGraphs\n'
        'run_elab Lean.modifyEnv fun env => Lean.Meta.Match.matcherExt.setState env {}\n\n')
    native_model = ('module\npublic import SelfcoreFamilyPackages\npublic import ElectionProgramPorts\n'
        'public meta import Lean\nimport all Lean.Meta.Match.Match\n\n' +
        record_header + record + '\nend ReducibleFlow.Statement\n')
    (OUT / 'PublicationArithmeticModels.lean').write_bytes(native_model.encode())
    native_witness = ('module\npublic import PublicationArithmeticModels\n\n@[expose] public section\n'
        'noncomputable section\nset_option maxHeartbeats 500000\nset_option maxRecDepth 5000\n'
        'universe u v w z\nnamespace ReducibleFlow.Statement\nopen ReducibleFlow.Formal\n\n'
        'theorem nativeArithmeticElectionProducer : UnifiedElectionProducerSpecification :=\n'
        '  unified_election_producer_specification_iff.mpr\n'
        '    ⟨compiled_some_election_package, bare_every_election_package⟩\n\n' +
        '\n\n'.join(witness_parts) + '\n\n'
        'def publicationArithmetic : PublicationArithmetic where\n' +
        '  arithmeticPrefix := nativePublicationArithmeticData' + str(stage_count) + '\n' + '\n'.join(constructors) +
        '\n\n#print axioms publicationArithmetic\nend ReducibleFlow.Statement\n')
    assert native_witness.startswith('module\npublic import PublicationArithmeticModels\n')
    assert native_witness.count('\npublic import ') == 1
    (OUT / 'PublicationArithmeticWitness.lean').write_bytes(native_witness.encode())
    global_text = []
    public_order, pending = [], set(public)
    while pending:
        ready = [name for name in chunks if name in pending and not
            ({child for child in dependencies[name] if not name.startswith(F) or child.startswith(F)} & pending)]
        assert ready, sorted(pending)
        public_order.extend(ready)
        pending -= set(ready)
    for namespace in ('Formal', 'Statement'):
        global_text.append('namespace ReducibleFlow.' + namespace + '\nopen Classical\nuniverse u v w z\n')
        if namespace == 'Formal':
            global_text.append('attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat\n')
        else:
            global_text.append('open ReducibleFlow.Formal\nopen scoped BigOperators\n')
        for name in public_order:
            if name in public and name.startswith('ReducibleFlow.' + namespace + '.'):
                global_text.append('\n' + layout(chunks[name][2].strip()) + '\n')
        instances = [short[S + name] for name in finite if S + name in public and
                     chunks[S + name][2].startswith('theorem ')]
        if namespace == 'Statement' and instances:
            global_text.append('\nattribute [local instance] ' + ' '.join(instances) + '\n')
        if namespace == 'Statement':
            # Copy ProtectedModels' actual proved finite instance verbatim.
            # A named proof matches the native constructor expression while
            # retaining a completely self-contained, hole-free proof here.
            global_text.append('\ninstance finiteTerminalGraphs {V : Type u} [Finite V] (a b : V) :\n'
                '    Finite {E : V → V → Prop // TwoRootTerminal E a b} := by infer_instance\n')
        global_text.append('\nend ReducibleFlow.' + namespace + '\n\n')
    challenge = ('module\npublic import Mathlib.SetTheory.Cardinal.Finite\n'
        'public import Mathlib.Data.Nat.Choose.Sum\npublic import Mathlib.LinearAlgebra.Matrix.Determinant.Basic\n'
        'public import Init.GrindInstances.Ring.Fin\npublic meta import Lean\nimport all Lean.Meta.Match.Match\n\n'
        '@[expose] public section\nnoncomputable section\n'
        'attribute [local instance 10] Classical.propDecidable\n\n' +
        'universe u v w z\n\n' + ''.join(global_text).replace('universe u v w z\n', '') +
        record_header.replace('universe u v w z\n', '') + record +
        '\ndef publicationArithmetic : PublicationArithmetic := by sorry\n\nend ReducibleFlow.Statement\n')
    carrier = parser((ROOT / 'ArithmeticCarrierModels.lean').read_text(encoding='utf-8'))
    carrier_text = layout(carrier['ArithmeticCarrierSpecification']['text'].strip())
    challenge = challenge.removesuffix('end ReducibleFlow.Statement\n')
    challenge += (carrier_text + '\n\ntheorem arithmetic_carrier_package : ArithmeticCarrierSpecification.{u,w} := by sorry\n\n'
        'end ReducibleFlow.Statement\n')
    challenge = challenge.replace('OfNat.ofNat 0', '(0 : Nat)')
    (OUT / 'PublicationArithmeticChallenge.lean').write_bytes(challenge.encode())
    report = dict(prototype=True, lines=len(challenge.splitlines()), bytes=len(challenge.encode()),
        sha256=hashlib.sha256(challenge.encode()).hexdigest(),
        within_caps=len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 102400,
        public_declarations=sorted(public), scalar_fields=field_rows, data_stage_count=stage_count,
        mathematical_claim_fields=[name for name, _, _ in claims],
        moved_without_demotion=['normalForm', 'selfcore'], native_witness_pass=False,
        full_value_uniqueness_pass=False, official_pass=False,
        note='All scalar equations and principal assertions are explicit in the record type.')
    (OUT / 'PROTOTYPE.json').write_bytes((json.dumps(report, indent=2) + '\n').encode())
    print(json.dumps({key: report[key] for key in ('lines', 'bytes', 'within_caps')}, indent=2))
    print('Public declarations:', len(public), 'equation/program fields:', len(field_rows), 'claim fields:', len(claims))


if __name__ == '__main__':
    main()
