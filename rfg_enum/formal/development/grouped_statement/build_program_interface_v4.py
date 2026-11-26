"""Source-size-guarded literal statement builder (v3 extraction unchanged).

The v3 builder and all its existing receipts are preserved byte for byte.
This version refuses to create any Lean source over the repository's
10,000-physical-line limit, even for an oversized development diagnostic.
It does not relax the separate final 1,000-line/100-KiB Challenge gate.

Only proposition proofs become holes. All computational bodies are retained.
Declaration bodies and hypotheses are preserved. Universe declarations are
shared, unused section binders are discarded, and dependency-ready declarations
with identical contexts share a section. Lexical helpers resolve through enclosing namespaces,
including proof terms erased from the kernel's computational dependency graph.
Historical fragment builders and receipts are not modified. A compiler-derived
DecidableEq instance is owned by the exact inductive source with its deriving
clause; it is regenerated from that body, never replaced by a data hole.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.machinery
import importlib.util
import json
import re
from program_instance_binders import preserve_finite_instance_parameters
from program_instance_bodies import classify_instance_body

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--formal', type=Path, required=True)
parser.add_argument('--report', type=Path, required=True)
parser.add_argument('--output', type=Path, required=True)
parser.add_argument('--challenge', required=True)
parser.add_argument('--solution', required=True)
parser.add_argument('--proof-module', required=True)
args = parser.parse_args()
formal = args.formal.resolve()
root = Path(__file__).resolve().parent
out = args.output.resolve()
out.mkdir(exist_ok=True)
report_path = args.report.resolve()
report = json.loads(report_path.read_text(encoding='utf-8'))
for name in (args.challenge, args.solution, args.proof_module):
    assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", name), name
assert args.challenge != args.solution
loader = importlib.machinery.SourceFileLoader('independent_port_syntax',
    str(formal/'evidence/migration/prepare_port.py.txt'))
spec = importlib.util.spec_from_loader(loader.name, loader)
syntax = importlib.util.module_from_spec(spec)
loader.exec_module(syntax)
pattern = re.compile(r'(?m)^(?:@\[[^\n]*\]\s+)?'
    r'(?:(?:public|private|protected|noncomputable|unsafe|partial)\s+)*'
    r'(theorem|def|abbrev|structure|inductive|class|instance)\s+([^\s(:{]+)')


def declarations(text):
    masked = syntax.masked(text)
    starts = list(pattern.finditer(masked))
    # Compute active scopes once, not by rescanning the entire file prefix
    # separately for every declaration in a large native source module.
    from bisect import bisect_right
    positions, contexts, active, stack = [0], [''], [], []
    commands = re.finditer(r'(?m)^[ \t]*(?:@\[[^\n]*\]\s+)?'
        r'(?:(?:public|private|protected|noncomputable|meta)\s+)*'
        r'(section|namespace|mutual|end|variable|universe)\b[^\n]*', masked)
    for command in commands:
        kind = command[1]
        if kind in {'section', 'namespace', 'mutual'}:
            stack.append(len(active))
        elif kind == 'end':
            assert stack, ('Unbalanced declaration context', command[0])
            active = active[:stack.pop()]
        else:
            active.append(text[command.start():command.end()].strip())
        positions.append(command.end())
        contexts.append('\n'.join(active))

    def context_at(position):
        return contexts[bisect_right(positions, position)-1]

    result = {}
    for index, hit in enumerate(starts):
        end = starts[index+1].start() if index+1 < len(starts) else len(text)
        boundary = re.search(r'(?m)^(?:end(?:\s+[\w.]+)?|section(?:\s+[\w.]+)?|'
            r'variable\b.*|universe\b.*|namespace\b.*|open\b.*|#print\b.*|'
            r'set_option\b.*|attribute\b.*)\s*$', masked[hit.end():end])
        if boundary:
            end = hit.end()+boundary.start()
        value = text[hit.start():end].rstrip()+'\n'
        value = re.sub(r'\n[ \t]*/-(?:(?!-/).)*-/[ \t\r\n]*$', '\n', value, flags=re.S)
        original_text = value
        if hit[1] in {'theorem', 'instance'}:
            # A theorem's type may begin with let-bindings. Prefer its proof
            # assignment, not a := occurring inside such a mathematical type.
            assignment = re.search(r'\s*:=\s*by\b', syntax.masked(value))
            if assignment is None:
                assignment = re.search(r'\s*:=\s*', syntax.masked(value))
            if assignment is not None:
                value = value[:assignment.start()]+' := by sorry\n'
            elif hit[1] == 'theorem':
                raise ValueError('Theorem proof assignment not found: '+hit[2])
            # An unrelated computational `instance ... where` in the same
            # source file is not a proof hole. Keep its body if selected;
            # the kernel audit separately rejects non-propositional holes.
        result[hit[2]] = dict(kind=hit[1], text=value, original_text=original_text,
            context=context_at(hit.start()))
    return result


inputs = {report_path.relative_to(root).as_posix(): hashlib.sha256(report_path.read_bytes()).hexdigest(),
    Path(__file__).name: hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'program_instance_binders.py': hashlib.sha256((root/'program_instance_binders.py').read_bytes()).hexdigest(),
    'program_instance_bodies.py': hashlib.sha256((root/'program_instance_bodies.py').read_bytes()).hexdigest()}
parsed, selected, keys = {}, {}, {}
compiled_declarations = {row['name']: row for row in report['declarations']}
for row in report['declarations']:
    prefix = next(p for p in ('ReducibleFlow.Formal.', 'ReducibleFlow.Statement.') if row['name'].startswith(p))
    module = row['source_module']
    if module not in parsed:
        relative = Path(module.replace('.', '/')+'.lean')
        path = root/relative
        if not path.is_file():
            path = formal/relative
        inputs[path.relative_to(formal).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
        try:
            parsed[module] = declarations(path.read_text(encoding='utf-8'))
        except AssertionError as error:
            raise AssertionError((module, str(error))) from error
    tail = row['name'].removeprefix(prefix)
    if tail not in parsed[module] and tail.startswith('instDecidableEq'):
        owner = tail.split('.', 1)[0].removeprefix('instDecidableEq')
        declaration = parsed[module].get(owner)
        assert declaration is not None and declaration['kind'] in {'inductive', 'structure'}, (tail, module)
        assert re.search(r'\bderiving\s+DecidableEq\b', declaration['text']), (tail, owner)
        tail = owner
    while tail not in parsed[module] and '.' in tail:
        tail = tail.rsplit('.', 1)[0]
    assert tail in parsed[module], (row['name'], module)
    owner = prefix+tail
    declaration = parsed[module][tail]
    selected[owner] = (classify_instance_body(declaration, compiled_declarations[owner]['kind'])
        if declaration['kind'] == 'instance' else dict(declaration))
    keys[row['name']] = prefix+tail

# The simplifier may inline this elementary constructor proof under Mathlib,
# while the native module hoists it. State the same proposition explicitly;
# Comparator still checks its original native proof and every data body.
cell_owner = 'ReducibleFlow.Formal.layerPlainProductionFirstCell'
cell_proof = cell_owner+'._proof_1'
if any(row['name'] == cell_proof for row in report['declarations']):
    assert next(row for row in report['declarations'] if row['name'] == cell_proof)['kind'] == 'auxiliary_proof'
    selected[cell_proof] = dict(kind='theorem', context='', text=
        'theorem layerPlainProductionFirstCell._proof_1 (targets : Nat) (oldClass eligible : Bool) :\n'
        '    layerNumericPlainCellCoefficient targets oldClass eligible (oldClass, false) ≠ 0 := by sorry\n')
    keys[cell_proof] = cell_proof
    original = selected[cell_owner]['text']
    header, separator, body = original.partition(':=')
    assert separator and 'cases oldClass' in body and '(oldClass, false)' in body
    selected[cell_owner]['text'] = header+':=\n  ⟨(oldClass, false), layerPlainProductionFirstCell._proof_1 targets oldClass eligible⟩\n'

# Native compilation hoists this constructor's outside proof before its
# reflexive zero proof. Mathlib-only compilation may reverse their numbers.
# Preserve both ORIGINAL propositions explicitly and leave the two data
# fields literal. Neither target is removed or weakened; exact comparison
# still checks both types and the complete enclosing mathematical claim.
unit_owner = 'ReducibleFlow.Formal.unitPoolNumericProfile'
unit_outside = unit_owner+'._proof_2'
unit_zero = unit_owner+'._proof_3'
if unit_owner in selected and all(name in compiled_declarations for name in (unit_outside, unit_zero)):
    for name in (unit_outside, unit_zero):
        assert compiled_declarations[name]['kind'] == 'auxiliary_proof'
        keys[name] = name
    selected[unit_outside] = dict(kind='theorem', context='', text=
        'theorem unitPoolNumericProfile._proof_2 (length : Nat) (beyond : 1 < length) :\n'
        '    singletonOrbitInventory 1 length = 0 := by sorry\n')
    selected[unit_zero] = dict(kind='theorem', context='', text=
        'theorem unitPoolNumericProfile._proof_3 :\n'
        '    singletonOrbitInventory 1 0 = singletonOrbitInventory 1 0 := by sorry\n')
    selected[unit_owner]['text'] = (
        'def unitPoolNumericProfile : NumericCycleProfile where\n'
        '  bound := 1\n'
        '  multiplicity := singletonOrbitInventory 1\n'
        '  zero := unitPoolNumericProfile._proof_3\n'
        '  outside := unitPoolNumericProfile._proof_2\n')

# Keep the original declarations, but share universe declarations and discard
# only genuinely unused section variables. This removes repeated proof-file
# scaffolding, not mathematical hypotheses or lines inside any declaration.
universes = set()
for declaration in selected.values():
    lines, groups, required = [], [], set(re.findall(r'[\w]+', syntax.masked(declaration['text'])))
    for line in declaration['context'].splitlines():
        if line.startswith('universe '):
            universes.update(line.split()[1:])
        elif line.startswith('variable '):
            binders = re.findall(r'\{[^{}]*\}|\([^()]*\)|\[[^\[\]]*\]', line[len('variable '):])
            assert ''.join(binders).replace(' ', '') == line[len('variable '):].replace(' ', ''), line
            groups.extend(binders)
        else:
            lines.append(line)
    keep = set()
    while True:
        before = len(keep)
        for index, binder in enumerate(groups):
            names, separator, body = binder[1:-1].partition(':')
            if not separator or set(names.split()) & required:
                keep.add(index)
                required.update(re.findall(r'[\w]+', body))
        if len(keep) == before:
            break
    if keep:
        lines.append('variable '+' '.join(binder for index, binder in enumerate(groups) if index in keep))
    declaration['context'] = '\n'.join(lines)

dependencies = {name: set() for name in selected}
for row in report['declarations']:
    key = keys[row['name']]
    dependencies[key].update(keys[d] for d in row['dependencies'] if d in keys and keys[d] != key)
for name, declaration in selected.items():
    lexical = syntax.masked(declaration['text'])
    heading = pattern.search(lexical)
    assert heading is not None, name
    # A qualified declaration's own name is not a reference to its parent
    # constant. Counting it would invent a cycle for explicit helper proofs.
    lexical = lexical[:heading.start(2)]+lexical[heading.end(2):]
    tokens = set(re.findall(r'[\w.]+', lexical))
    tokens.update(token.split('.', 1)[0] for token in list(tokens))
    namespace = name.rsplit('.', 1)[0]
    # Lean resolves a short identifier through all enclosing namespaces, not
    # only the innermost one. For example MarkedPeelBlock.returnState invokes
    # the Formal.return_base_reducible proof in a structure field. Its proof
    # is erased from the data closure, but it must precede the literal source.
    scopes = [''] + [namespace[:index+1] for index, char in enumerate(namespace) if char == '.'] + [namespace+'.']
    dependencies[name].update(other for other in selected if other != name
        and any(other.startswith(scope) and other[len(scope):] in tokens for scope in scopes))
for name, requirements in {
    'gammaPartitionCensus': ['gamma_choice_finite', 'finitePartitionBlock'],
    'gammaInverseSum': ['finitePartitions'],
    'gammaPhysicalCensus': ['finiteSomewhereGraphs', 'gammaOrbitFinite'],
    'gammaDeterminant': ['gamma_label_iso_finite'],
}.items():
    key = 'ReducibleFlow.Statement.'+name
    if key in dependencies:
        dependencies[key].update('ReducibleFlow.Statement.'+requirement for requirement in requirements)
plain_setoid = 'ReducibleFlow.Formal.graphFamilyPlainSetoid'
if plain_setoid in dependencies:
    dependencies[plain_setoid].update('ReducibleFlow.Formal.GraphIso.'+method
        for method in ('refl', 'symm', 'trans'))

chunks = ['module\npublic import Mathlib.SetTheory.Cardinal.Finite\n'
    'public import Mathlib.Data.Nat.Choose.Sum\npublic import Init.GrindInstances.Ring.Fin\n\n'
    '/-! Independent mathematical interface under development; not a whole-paper release. -/\n'
    '@[expose] public section\nnoncomputable section\n']
if universes:
    chunks.append('universe '+' '.join(sorted(universes))+'\n\n')
emitted = set()
for namespace in ('Formal', 'Statement'):
    if namespace == 'Formal':
        chunks.append('section NativeArithmeticInstances\n'
            'attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat\n')
    chunks.append(f'namespace ReducibleFlow.{namespace}\nopen Classical\n')
    if namespace == 'Statement':
        chunks.append('open ReducibleFlow.Formal\nopen scoped BigOperators\n')
    context_open = None
    pending = [name for name in selected if name.startswith(f'ReducibleFlow.{namespace}.')]
    while any(name not in emitted for name in pending):
        ready = [name for name in pending if name not in emitted and dependencies[name] <= emitted]
        assert ready, {name: sorted(dependencies[name]-emitted) for name in pending if name not in emitted}
        name = next((name for name in ready if selected[name]['context'] == context_open), ready[0])
        context = selected[name]['context']
        fresh_context = '[Finite ' in context
        if context_open != context or fresh_context:
            if context_open:
                chunks.append('end\n\n')
            if context:
                chunks.append('section\n'+context+'\n')
            context_open = context
        value = selected[name]['text']
        if selected[name]['kind'] == 'instance':
            value = preserve_finite_instance_parameters(value, context)
        chunks.append(value+'\n')
        if fresh_context:
            chunks.append('end\n\n')
            context_open = None
        if name.endswith(('.gamma_choice_finite', '.gamma_label_iso_finite', '.cycle_partition_finite')):
            if context_open:
                chunks.append('end\n\n')
                context_open = None
            chunks.append(f"attribute [local instance] {name.rsplit('.', 1)[1]}\n\n")
        emitted.add(name)
    if context_open:
        chunks.append('end\n\n')
    chunks.append(f'end ReducibleFlow.{namespace}\n\n')
    if namespace == 'Formal':
        chunks.append('end NativeArithmeticInstances\n\n')

claim = ''.join(chunks).rstrip()+'\n'
assert len(claim.splitlines()) <= 10000, (
    'Repository Lean-source limit exceeded; split/normalize the mathematical interface '
    'before writing this candidate', len(claim.splitlines()))
(out/(args.challenge+'.lean')).write_bytes(claim.encode())
(out/(args.solution+'.lean')).write_bytes(('module\npublic import '+args.proof_module+'\n').encode())
named = sorted(name for name, row in selected.items() if row['kind'] in {'theorem', 'instance'})
aux = sorted(row['name'] for row in report['declarations'] if row['kind'] == 'auxiliary_proof')
targets = sorted(set(named) | set(aux))
config = dict(challenge_module=args.challenge, solution_module=args.solution, theorem_names=targets,
    definition_names=[], permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'])
(out/'comparator.json').write_bytes((json.dumps(config, indent=2)+'\n').encode())
summary = dict(whole_paper_complete=False, lines=len(claim.splitlines()), bytes=len(claim.encode()),
    sha256=hashlib.sha256(claim.encode()).hexdigest(), theorem_targets=len(targets),
    named_proposition_targets=named, proposition_only_compiler_auxiliaries=aux,
    unconstrained_computational_definition_holes=0, inputs=inputs, declarations=sorted(selected),
    invocation={k: str(v) for k, v in vars(args).items()})
(out/'BUILD_REPORT.json').write_bytes((json.dumps(summary, indent=2)+'\n').encode())
print(json.dumps({k: summary[k] for k in ('whole_paper_complete', 'lines', 'bytes', 'sha256',
    'theorem_targets', 'unconstrained_computational_definition_holes')}, indent=2))
