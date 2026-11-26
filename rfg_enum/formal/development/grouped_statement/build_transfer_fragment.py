"""Extract the audited arithmetic data closure; no whole-paper claim is made."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import importlib.machinery
import json
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--formal', type=Path, required=True)
args = parser.parse_args()
root = Path(__file__).resolve().parent
formal = args.formal.resolve()
historical = formal / 'development/whole-paper-interface'
receipt = json.loads((historical / 'SOURCE_SPLIT.json').read_text(encoding='utf-8'))
source = receipt['original_prefix']
inputs = {}
for name in ['build_transfer_fragment.py', 'transfer_statement_dependencies.json']:
    inputs[name] = hashlib.sha256((root / name).read_bytes()).hexdigest()
for row in receipt['parts']:
    data = (historical / row['path']).read_bytes()
    assert hashlib.sha256(data).hexdigest() == row['sha256']
    inputs[str((historical / row['path']).relative_to(formal))] = row['sha256']
    source += data[row['body_offset_bytes']:row['body_offset_bytes'] + row['body_size_bytes']].decode()
assert hashlib.sha256(source.encode()).hexdigest() == receipt['original_sha256']
loader = importlib.machinery.SourceFileLoader('profile_port_syntax',
    str(formal / 'evidence/migration/prepare_port.py.txt'))
spec = importlib.util.spec_from_loader(loader.name, loader)
syntax = importlib.util.module_from_spec(spec)
loader.exec_module(syntax)
pattern = re.compile(r'(?m)^(?:(?:public|private|protected|noncomputable|unsafe|partial)\s+)*'
                     r'(theorem|def|abbrev|structure|inductive|class)\s+([^\s(:{]+)')

def declarations(text):
    masked = syntax.masked(text)
    starts = list(pattern.finditer(masked))
    result = {}
    for i, hit in enumerate(starts):
        end = starts[i + 1].start() if i + 1 < len(starts) else len(text)
        scope = re.search(r'(?m)^(?:end(?:\s+[\w.]+)?|section(?:\s+[\w.]+)?|'
                          r'variable\b.*|universe\b.*|namespace\b.*|open\b.*|#print\b.*|'
                          r'set_option\b.*)\s*$', masked[hit.end():end])
        if scope:
            end = hit.end() + scope.start()
        value = text[hit.start():end].rstrip() + '\n'
        # A doc comment immediately before the next declaration belongs to
        # that declaration, not to the selected predecessor.
        while True:
            trimmed = re.sub(r'\n[ \t]*/-(?:(?!-/).)*-/[ \t\r\n]*$', '\n', value, flags=re.S)
            if trimmed == value:
                break
            value = trimmed
        result[hit[2]] = dict(kind=hit[1], text=value)
    return result

parts = declarations(source)
loop_source = formal / 'LoopEncoding.lean'
loop_bytes = loop_source.read_bytes()
inputs['LoopEncoding.lean'] = hashlib.sha256(loop_bytes).hexdigest()
loop_declarations = declarations(loop_bytes.decode())
for name in ['rooted_iso_refl', 'rooted_iso_symm', 'rooted_iso_trans']:
    parts[name] = loop_declarations[name]
exit_source = formal / 'RootExitIsomorphism.lean'
exit_bytes = exit_source.read_bytes()
inputs['RootExitIsomorphism.lean'] = hashlib.sha256(exit_bytes).hexdigest()
exit_declarations = declarations(exit_bytes.decode())
for name in ['root_exit_iso_refl', 'root_exit_iso_symm', 'root_exit_iso_trans']:
    parts[name] = exit_declarations[name]
new_parts = {}
for name in ['ProfileModels', 'ProfileEngine', 'ProfileEnginePublication', 'OrbitModels', 'OrbitPackages',
             'EndpointModels', 'EndpointPackages', 'TransferModels', 'TransferPackages']:
    data = (root / (name + '.lean')).read_bytes()
    inputs[name + '.lean'] = hashlib.sha256(data).hexdigest()
    new_parts.update(declarations(data.decode()))
constraint_names = [name for name in new_parts if name.startswith('publication_cycle_')]
for name in constraint_names:
    parts[name] = new_parts.pop(name)
report = json.loads((root / 'transfer_statement_dependencies.json').read_text(encoding='utf-8'))
# The historical Challenge contains observationally equal unfoldings of some
# definitions. Comparator compares ConstantInfo, so use actual proof-side
# source bodies for every native declaration, never those normalizations.
native_sources = {}
for row in report['declarations']:
    if not row['name'].startswith('ReducibleFlow.Formal.'):
        continue
    module = row['source_module']
    native = formal / (module.replace('.', '/') + '.lean')
    if not native.is_file():
        continue
    if module not in native_sources:
        data = native.read_bytes()
        inputs[str(native.relative_to(formal))] = hashlib.sha256(data).hexdigest()
        native_sources[module] = declarations(data.decode())
    tail = row['name'].removeprefix('ReducibleFlow.Formal.')
    if tail in native_sources[module]:
        parts[tail] = native_sources[module][tail]
selected = set()
# Lean may share definitionally equal proof terms with an imported theorem;
# retain this literal source-level bound proof as well as kernel references.
queue = [('Statement', 'cycle_vertex_positive'), ('Statement', 'rotation_position_iterate'),
         ('Statement', 'rotation_mod_bound')]
queue += [('Statement', name) for name in new_parts if name.startswith('publication_rotation_')]
queue += [('Formal', name) for name in ['rooted_iso_refl', 'rooted_iso_symm', 'rooted_iso_trans']]
queue += [('Formal', name) for name in ['root_exit_iso_refl', 'root_exit_iso_symm', 'root_exit_iso_trans']]
queue += [('Formal', name) for name in constraint_names]
for row in report['declarations']:
    name = row['name']
    namespace = 'Statement' if name.startswith('ReducibleFlow.Statement.') else 'Formal'
    tail = name.removeprefix('ReducibleFlow.' + namespace + '.')
    table = new_parts if namespace == 'Statement' else parts
    if tail not in table and '.' not in tail:
        native = formal / (row['source_module'].replace('.', '/') + '.lean')
        if native.is_file():
            data = native.read_bytes()
            inputs[str(native.relative_to(formal))] = hashlib.sha256(data).hexdigest()
            extra = declarations(data.decode())
            if tail in extra:
                table[tail] = extra[tail]
    while tail not in table and '.' in tail:
        tail = tail.rsplit('.', 1)[0]
    if tail not in table:
        raise ValueError('No ordinary source declaration for ' + name)
    queue.append((namespace, tail))

while queue:
    namespace, name = queue.pop()
    key = (namespace, name)
    if key in selected:
        continue
    selected.add(key)
    declaration = (new_parts if namespace == 'Statement' else parts)[name]
    value = declaration['text']
    if declaration['kind'] == 'theorem':
        value = value[:re.search(r'\s:=\s', syntax.masked(value)).start()] + ' := by sorry\n'
        declaration = {**declaration, 'text': value}
        (new_parts if namespace == 'Statement' else parts)[name] = declaration
    # The Lean report follows exact kernel constants, including proof-field
    # references but never theorem bodies. Lexical tokens are deliberately not
    # used: a local binder named n/different is not a global declaration.

theorems = [f'ReducibleFlow.{ns}.{name}' for ns, name in selected
            if (new_parts if ns == 'Statement' else parts)[name]['kind'] == 'theorem']
chunks = ['module\npublic import Mathlib.SetTheory.Cardinal.Finite\n'
          'public import Mathlib.Data.Nat.Choose.Sum\n\n'
          '/-! Independent finite profile recurrence and Burnside interface; not whole-paper coverage. -/\n'
          '@[expose] public section\nnoncomputable section\n']
for namespace, table in [('Formal', parts), ('Statement', new_parts)]:
    if namespace == 'Formal':
        chunks.append('section NativeArithmeticInstances\n'
          'attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat\n')
    chunks.append(f'namespace ReducibleFlow.{namespace}\nuniverse u w v z\n')
    if namespace == 'Formal':
        chunks.append('variable {V : Type u} {W : Type w} {I : Type u}\nopen Classical\n')
    else:
        chunks.append('open ReducibleFlow.Formal\n')
    names = [name for name in table if (namespace, name) in selected]
    positions = {name: i for i, name in enumerate(names)}
    dependencies = {}
    for name in names:
        tokens = set(re.findall(r'[\w.]+', syntax.masked(table[name]['text'])))
        dependencies[name] = (tokens & set(names)) - {name}
    emitted = set()
    while len(emitted) < len(names):
        ready = [name for name in names if name not in emitted and dependencies[name] <= emitted]
        if not ready:
            raise ValueError('Cyclic extracted source dependencies: ' + repr({
                name: sorted(dependencies[name] - emitted) for name in names if name not in emitted}))
        name = min(ready, key=positions.get)
        # Factorial and the vector carrier originate in distinct native
        # modules. Isolate this matcher's code-generation cache key so a
        # combined statement does not substitute Factorial.match_1 into
        # ArithmeticPartitionVector._f. The generated kernel value is unchanged.
        if namespace == 'Formal' and name == 'Factorial':
            chunks.append('set_option bootstrap.genMatcherCode false in\n')
        chunks.append(table[name]['text'] + '\n')
        emitted.add(name)
    chunks.append(f'end ReducibleFlow.{namespace}\n\n')
    if namespace == 'Formal':
        chunks.append('end NativeArithmeticInstances\n\n')
claim = ''.join(chunks).rstrip() + '\n'
target = root / 'transfer'
target.mkdir(exist_ok=True)
(target / 'TransferChallenge.lean').write_bytes(claim.encode())
(target / 'TransferSolution.lean').write_bytes(b'module\npublic import TransferPackages\n')
constraints = {
    'unitPoolNumericProfile': ['publication_cycle_unit_bound', 'publication_cycle_unit_multiplicity'],
    'numericCycleAnchorSelection': ['publication_cycle_anchor_value'],
    'arithmeticPartitionNumericProfile': ['publication_cycle_partition_fields'],
    'numericCycleProfileSum': ['publication_cycle_sum_fields'],
    'numericCycleRemainderProfile': ['publication_cycle_remainder_fields'],
    'numericCycleSelectedProfile': ['publication_cycle_selected_fields'],
    'numericCycleProfileQuotient': ['publication_cycle_quotient_fields'],
    'numericCycleProfileRemoveUnit': ['publication_cycle_remove_unit_fields'],
    'numericInventoryRemoveCycle': ['publication_cycle_remove_fields'],
    'finListing': ['publication_cycle_fin_elements'],
    'boundedDigitVectorListing': ['publication_cycle_vector_elements'],
    'numericCycleVectorArithmeticListing': ['publication_cycle_selection_elements']}
constraints = {'ReducibleFlow.Formal.' + name: ['ReducibleFlow.Formal.' + theorem for theorem in names]
               for name, names in constraints.items()}
rotation_constraints = {
    'rotationZero': 'publication_rotation_zero',
    'rotationOne': 'publication_rotation_one',
    'rotationNext': 'publication_rotation_next',
    'rotationOrigin': 'publication_rotation_origin',
    'rotationStep': 'publication_rotation_step',
    'rotationReturnNext': 'publication_rotation_return_next',
    'rotationRegionReturn': 'publication_rotation_return'}
constraints.update({'ReducibleFlow.Statement.' + name: ['ReducibleFlow.Statement.' + theorem]
                    for name, theorem in rotation_constraints.items()})
assert all(name in theorems for names in constraints.values() for name in names)
config = dict(challenge_module='TransferChallenge', solution_module='TransferSolution',
              theorem_names=sorted(theorems),
              definition_names=sorted(constraints),
              permitted_axioms=['propext', 'Classical.choice', 'Quot.sound'])
(target / 'comparator.json').write_bytes((json.dumps(config, indent=2) + '\n').encode())
summary = dict(whole_paper_complete=False, lines=len(claim.splitlines()), bytes=len(claim.encode()),
    sha256=hashlib.sha256(claim.encode()).hexdigest(), theorem_targets=len(theorems),
    declarations=[f'ReducibleFlow.{ns}.{name}' for ns, name in sorted(selected)], inputs=inputs)
(target / 'CONSTRAINED_IMPLEMENTATIONS.json').write_bytes((json.dumps(constraints, indent=2)+'\n').encode())
(target / 'BUILD_REPORT.json').write_bytes((json.dumps(summary, indent=2) + '\n').encode())
print(json.dumps({key: value for key, value in summary.items() if key not in ['declarations', 'inputs']}, indent=2))
if len(claim.splitlines()) > 1000 or len(claim.encode()) > 102400:
    raise ValueError('The independent profile fragment exceeds its hard cap')
