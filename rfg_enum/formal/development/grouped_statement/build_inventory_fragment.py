"""Extract the exact, enumeration-independent finite-sum statement closure.

Kernel dependency reports, not lexical guesses, choose the declarations.
Only proposition proofs are replaced by deliberate Challenge holes. All
computational definitions retain their actual proof-side source bodies.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.machinery
import importlib.util
import json
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--formal', type=Path, required=True)
args = parser.parse_args()
formal = args.formal.resolve()
root = Path(__file__).resolve().parent
report_path = root/'inventory_statement_dependencies.json'
report = json.loads(report_path.read_text(encoding='utf-8'))
loader = importlib.machinery.SourceFileLoader('inventory_port_syntax',
    str(formal/'evidence/migration/prepare_port.py.txt'))
spec = importlib.util.spec_from_loader(loader.name, loader)
syntax = importlib.util.module_from_spec(spec)
loader.exec_module(syntax)
pattern = re.compile(r'(?m)^(?:(?:public|private|protected|noncomputable|unsafe|partial)\s+)*'
                     r'(theorem|def|abbrev|structure|inductive|class)\s+([^\s(:{]+)')

def parse_declarations(text):
    masked = syntax.masked(text)
    starts = list(pattern.finditer(masked))
    result = {}
    for i, hit in enumerate(starts):
        end = starts[i+1].start() if i+1 < len(starts) else len(text)
        scope = re.search(r'(?m)^(?:end(?:\s+[\w.]+)?|section(?:\s+[\w.]+)?|'
                          r'variable\b.*|universe\b.*|namespace\b.*|open\b.*|#print\b.*|'
                          r'set_option\b.*|attribute\b.*)\s*$', masked[hit.end():end])
        if scope:
            end = hit.end()+scope.start()
        value = text[hit.start():end].rstrip()+'\n'
        while True:
            trimmed = re.sub(r'\n[ \t]*/-(?:(?!-/).)*-/[ \t\r\n]*$', '\n', value, flags=re.S)
            if trimmed == value:
                break
            value = trimmed
        preceding = text[starts[i-1].end() if i else 0:hit.start()]
        docs = re.search(r'/--(?:(?!-/).)*-/\s*$', preceding, flags=re.S)
        doc = docs[0].strip()+'\n' if docs else ''
        if hit[1] == 'theorem':
            assign = re.search(r'\s:=\s', syntax.masked(value))
            assert assign, hit[2]
            value = value[:assign.start()]+' := by sorry\n'
        result[hit[2]] = {'kind': hit[1], 'text': doc+value}
    return result

modules = {}
inputs = {report_path.name: hashlib.sha256(report_path.read_bytes()).hexdigest(),
          Path(__file__).name: hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
selected = {}
row_keys = {}
for row in report['declarations']:
    name = row['name']
    prefix = next((p for p in ('ReducibleFlow.Formal.', 'ReducibleFlow.Statement.')
                   if name.startswith(p)), None)
    if prefix is None:
        raise ValueError('Unknown mathematical namespace: '+name)
    module = row['source_module']
    if module not in modules:
        relative = Path(module.replace('.', '/')+'.lean')
        source = root/relative
        if not source.is_file():
            source = formal/relative
        data = source.read_bytes()
        inputs[source.relative_to(formal).as_posix()] = hashlib.sha256(data).hexdigest()
        modules[module] = parse_declarations(data.decode('utf-8'))
    tail = name.removeprefix(prefix)
    while tail not in modules[module] and '.' in tail:
        tail = tail.rsplit('.', 1)[0]
    if tail not in modules[module]:
        raise ValueError('No literal source for '+name+' in '+module)
    key = prefix+tail
    value = modules[module][tail]
    if key in selected:
        assert selected[key] == value, key
    else:
        selected[key] = value
    row_keys[name] = key

dependencies = {key: set() for key in selected}
for row in report['declarations']:
    key = row_keys[row['name']]
    dependencies[key] |= {row_keys[name] for name in row['dependencies'] if name in row_keys}
    dependencies[key].discard(key)

# Proof irrelevance can cause elaboration to share a different bound/relation
# proof from the literal source. Keep explicitly written, already-selected
# theorem references before the definitions that use them as proof fields.
# Computational dependencies remain the exact kernel-reported ones.
for key, declaration in selected.items():
    tokens = set(re.findall(r'[\w.]+', syntax.masked(declaration['text'])))
    namespace = key.rsplit('.', 1)[0]
    for other, other_declaration in selected.items():
        if (other != key and other_declaration['kind'] == 'theorem' and
            other.rsplit('.', 1)[0] == namespace and
            other.rsplit('.', 1)[1] in tokens):
            dependencies[key].add(other)

chunks = [
    'module\npublic import Mathlib.SetTheory.Cardinal.Finite\n'
    'public import Mathlib.Data.Nat.Choose.Sum\n\n',
    '/-! Independent finite-partition convolution core. This is not yet the whole-paper interface. -/\n',
    '@[expose] public section\nnoncomputable section\n',
]
emitted = set()
for ns in ('Formal', 'Statement'):
    if ns == 'Formal':
        chunks.append('section NativeArithmeticInstances\n'
                      'attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat\n')
    chunks.append('namespace ReducibleFlow.'+ns+'\nuniverse u w v z\n')
    chunks.append('variable {V : Type u} {W : Type w} {I : Type u}\nopen Classical\n'
                  if ns == 'Formal' else 'open ReducibleFlow.Formal\n')
    names = [name for name in selected if name.startswith('ReducibleFlow.'+ns+'.')]
    while any(name not in emitted for name in names):
        ready = [name for name in names if name not in emitted and dependencies[name] <= emitted]
        if not ready:
            raise ValueError('Cyclic source dependencies: '+repr({name: sorted(dependencies[name]-emitted)
                for name in names if name not in emitted}))
        name = ready[0]
        # These matches originate in distinct proof modules. Do not let the
        # combined Challenge reuse inventoryTransition.match_1 for cycleRank
        # (or a different arithmetic match for Factorial). This changes no
        # equation or kernel primitive; the exact matcher names remain native.
        if name in ('ReducibleFlow.Formal.Factorial', 'ReducibleFlow.Statement.cycleRank'):
            chunks.append('set_option bootstrap.genMatcherCode false in\n')
        chunks.append(selected[name]['text']+'\n')
        if name == 'ReducibleFlow.Statement.cycle_partition_finite':
            chunks.append('attribute [local instance] cycle_partition_finite\n\n')
        emitted.add(name)
    chunks.append('end ReducibleFlow.'+ns+'\n\n')
    if ns == 'Formal':
        chunks.append('end NativeArithmeticInstances\n\n')

claim = ''.join(chunks).rstrip()+'\n'
out = root/'inventory'
out.mkdir(exist_ok=True)
(out/'InventoryChallenge.lean').write_bytes(claim.encode('utf-8'))
(out/'InventorySolution.lean').write_bytes(b'module\npublic import InventoryEndpointPackages\n')
targets = sorted(name for name, row in selected.items() if row['kind'] == 'theorem')
constraints = {
    'unitPoolNumericProfile': ['publication_cycle_unit_bound', 'publication_cycle_unit_multiplicity'],
    'numericCycleAnchorSelection': ['publication_cycle_anchor_value'],
    'numericCycleProfileSum': ['publication_cycle_sum_fields'],
    'numericCycleRemainderProfile': ['publication_cycle_remainder_fields'],
    'numericCycleSelectedProfile': ['publication_cycle_selected_fields'],
    'numericCycleProfileQuotient': ['publication_cycle_quotient_fields'],
    'numericCycleProfileRemoveUnit': ['publication_cycle_remove_unit_fields'],
    'numericInventoryRemoveCycle': ['publication_cycle_remove_fields'],
    'finListing': ['publication_cycle_fin_elements'],
    'cyclePartitionNumericProfile': ['publication_inventory_partition_fields'],
}
constraints = {'ReducibleFlow.Formal.'+name: ['ReducibleFlow.Formal.'+item for item in values]
               for name, values in constraints.items()}
assert all(name in selected and all(item in targets for item in values)
           for name, values in constraints.items())
config = dict(challenge_module='InventoryChallenge', solution_module='InventorySolution',
              theorem_names=targets, definition_names=sorted(constraints),
              permitted_axioms=['propext', 'Classical.choice', 'Quot.sound'])
(out/'CONSTRAINED_IMPLEMENTATIONS.json').write_bytes((json.dumps(constraints, indent=2)+'\n').encode())
(out/'comparator.json').write_bytes((json.dumps(config, indent=2)+'\n').encode())
summary = dict(whole_paper_complete=False, lines=len(claim.splitlines()), bytes=len(claim.encode()),
    sha256=hashlib.sha256(claim.encode()).hexdigest(), theorem_targets=len(targets),
    computational_definition_holes=0, fully_field_constrained_constructors=len(constraints),
    inputs=inputs, declarations=sorted(selected))
(out/'BUILD_REPORT.json').write_bytes((json.dumps(summary, indent=2)+'\n').encode())
print(json.dumps({key: value for key, value in summary.items() if key not in ('inputs','declarations')}, indent=2))
assert summary['lines'] <= 1000 and summary['bytes'] <= 102400, 'Independent statement exceeds the hard cap'
