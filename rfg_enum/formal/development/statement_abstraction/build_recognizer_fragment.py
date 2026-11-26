"""Extract an independent recognition fragment, not a whole-paper release.

All graph semantics are copied from the authenticated historical Challenge.
The concrete finite-state implementation appears only in the Solution bridge.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.machinery
import importlib.util
import json
import re

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo',type=Path,default=Path(__file__).resolve().parents[4])
parser.add_argument('--reports',type=Path,required=True)
parser.add_argument('--solution-source',type=Path,default=Path(__file__).resolve().parent/'recognition/Solution.lean')
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()
stage=args.reports.resolve()
repo=args.repo.resolve()
assert not args.output.resolve().is_relative_to(repo), 'Generate outside the repository, then review before integration'
formal = repo/'rfg_enum/formal'
root = formal/'development/whole-paper-interface'
receipt = json.loads((root/'SOURCE_SPLIT.json').read_text())
source = receipt['original_prefix']
for row in receipt['parts']:
    data = (root/row['path']).read_bytes()
    assert hashlib.sha256(data).hexdigest() == row['sha256']
    source += data[row['body_offset_bytes']:row['body_offset_bytes']+row['body_size_bytes']].decode()
assert hashlib.sha256(source.encode()).hexdigest() == receipt['original_sha256']
loader = importlib.machinery.SourceFileLoader('port_syntax',str(formal/'evidence/migration/prepare_port.py.txt'))
spec = importlib.util.spec_from_loader(loader.name,loader)
port = importlib.util.module_from_spec(spec)
loader.exec_module(port)
code = port.masked(source)
assert len(source.splitlines()) == len(code.splitlines()), (len(source.splitlines()),len(code.splitlines()))
pattern = re.compile(r'(?m)^(?:(?:public|private|protected|noncomputable|unsafe|partial)\s+)*(theorem|def|abbrev|structure|inductive|class)\s+([^\s(:{]+)')
starts = list(pattern.finditer(code))
parts = {}
for i,hit in enumerate(starts):
    end = starts[i+1].start() if i+1 < len(starts) else len(source)
    scope = re.search(r'(?m)^(?:end(?:\s+[\w.]+)?|section(?:\s+[\w.]+)?|variable\b.*|universe\b.*|namespace\b.*)\s*$',code[hit.end():end])
    if scope:
        end = hit.end()+scope.start()
    parts[hit[2]] = dict(kind=hit[1],text=source[hit.start():end].rstrip()+'\n',start=hit.start())

# Replay actual scopes rather than guessing universe/implicit-variable binders.
scopes = [[]]
names = []
contexts = {}
offset = 0
for line_number,(raw, masked) in enumerate(zip(source.splitlines(keepends=True),code.splitlines(keepends=True)),1):
    clean = masked.strip()
    if not raw.startswith((' ', '\t')):
        clean = re.sub(r'^@\[[^]]*\]\s*','',clean)
        opening = re.fullmatch(r'(?:namespace|(?:(?:public|noncomputable) )?section)(?:\s+([\w.]+))?',clean)
        if opening:
            scopes.append([raw])
            names.append(opening[1] or '')
        elif clean == 'mutual':
            scopes.append([raw])
            names.append('')
        elif re.fullmatch(r'end(?:\s+[\w.]+)?',clean):
            assert names,(line_number,raw)
            assert clean == 'end' or clean[4:] == names[-1], (line_number,clean,names[-5:])
            scopes.pop()
            names.pop()
        elif clean.startswith(('universe ','variable ','open ','set_option ')):
            scopes[-1].append(raw)
        else:
            match = pattern.match(masked)
            if match:
                contexts[match[2]] = (tuple(tuple(scope) for scope in scopes[1:]),tuple(names))
    offset += len(raw)

selected = set()
graph_roots = {'ElectionSPNetworkExpression','electionSPNetworkGraph','ElectionOriginalProperBlockCondition','FiniteListing'}
environment = {row['name']:row for row in json.loads((stage/'statement_dependencies.json').read_text())['declarations']}
actual, queue = set(), {'ReducibleFlow.Formal.'+name for name in graph_roots}
while queue:
    name = queue.pop()
    if name in actual or name not in environment:
        continue
    actual.add(name)
    declaration = environment[name]
    queue.update(declaration['type_dependencies'])
    queue.update(declaration.get('value_dependencies',[]))
    if declaration['kind']=='inductive':
        queue.update(n for n,d in environment.items() if d['kind']=='constructor' and n.startswith(name+'.'))
pending = set(graph_roots) | {'election_mso_series_ENTIRE_three_boundary_cases',
                              'election_mso_series_ENTIRE_two_pole_cases'}
while pending:
    name = pending.pop()
    if name in selected or name not in parts:
        continue
    selected.add(name)
    pending.update(token for token in re.findall(r'[\w.]+',port.masked(parts[name]['text']))
                   if token in parts and 'ReducibleFlow.Formal.'+token in actual)
assert 'ElectionOriginalBlockFiniteState' not in selected
assert 'electionSPExecutableNetworkState' not in selected

ledger=json.loads((root/'CONSTRAINED_IMPLEMENTATIONS.json').read_text())
implementation_rows=[row for row in ledger['implementations']
                     if row['name'].removeprefix('ReducibleFlow.Formal.') in selected]
constraint_names={name.removeprefix('ReducibleFlow.Formal.') for row in implementation_rows
                  for name in row['selected_constraints']}
selected.update(constraint_names)

def render(names, proof_rfl=False):
    body=[]
    previous=()
    previous_names=()
    for name in sorted(names,key=lambda n:parts[n]['start']):
        frames, active=contexts[name]
        replay=''.join(line for frame in frames for line in frame)
        assert '\nmutual\n' not in replay, 'Extract mutual blocks as a unit, never separate their declarations'
        shared=0
        while shared < min(len(previous),len(frames)) and previous[shared]==frames[shared]:
            shared+=1
        declaration=parts[name]['text']
        if proof_rfl:
            declaration,count=re.subn(r':=\s*by\s+sorry\s*$',':= by rfl\n',declaration)
            assert count==1,name
        body += [''.join('end'+(' '+scope if scope else '')+'\n' for scope in reversed(previous_names[shared:])),
                 ''.join(line for frame in frames[shared:] for line in frame),declaration,'\n']
        previous,previous_names=frames,active
    body += [''.join('end'+(' '+scope if scope else '')+'\n' for scope in reversed(previous_names))]
    return ''.join(body)

header = ('module\npublic import Init.Data.Rat.Lemmas\npublic import Init.Data.List.Sort.Basic\n'
          '/-! Independent finite-state recognition fragment only. Not the whole-paper Challenge. -/\n')
bridge = args.solution_source.read_text(encoding='utf-8')
closing='end ReducibleFlow.Publication\n'
bridge=bridge[:bridge.index(closing)+len(closing)]
specification = bridge[bridge.index('namespace ReducibleFlow.Publication'):bridge.index('def concreteNetworkRecognizer')]
claim = bridge[bridge.index('theorem finite_network_recognizer_exists'):bridge.index('#print axioms')]
claim = claim[:claim.index(' := by')]+' := by sorry\n'
text = header+render(selected)+'@[expose] public section\n'+specification+claim+'end ReducibleFlow.Publication\n'
target = args.output.resolve()
target.mkdir(exist_ok=True)
def emit(name,value):
    (target/name).write_bytes(value.encode('utf-8'))
emit('Challenge.lean',text)
solution_source=(root/'Solution.lean').read_text(encoding='utf-8')
rfl_constraints=set()
for name in constraint_names:
    if not name.startswith('publication_'):
        continue
    proof=re.search(r'(?m)^theorem '+re.escape(name)+r'\b[\s\S]*?(?=\n(?:theorem|end|section)\b|\Z)',solution_source)
    assert proof and re.search(r':=\s*by\s+rfl\s*$',proof[0]),name
    rfl_constraints.add(name)
emit('Solution.lean',bridge+'\n'+render(rfl_constraints,proof_rfl=True))
theorems = ['ReducibleFlow.Formal.'+n for n in selected if parts[n]['kind']=='theorem']
theorems += ['ReducibleFlow.Publication.finite_network_recognizer_exists']
emit('comparator.json',json.dumps(dict(
    challenge_module='Challenge',solution_module='Solution',
    theorem_names=sorted(theorems),definition_names=[row['name'] for row in implementation_rows],
    permitted_axioms=['propext','Quot.sound','Classical.choice']),indent=2)+'\n')
report = dict(partial_recognition_fragment_only=True,whole_paper_interface_complete=False,
    lines=len(text.splitlines()),bytes=len(text.encode()),
    declaration_sources=len(selected),selected_theorems=sorted(theorems),
    original_challenge_sha256=receipt['original_sha256'],
    challenge_sha256=hashlib.sha256(text.encode()).hexdigest(),
    graph_semantics_explicit=True,concrete_mso_state_absent_from_challenge=True)
emit('CONSTRAINED_IMPLEMENTATIONS.json',json.dumps(dict(
    purpose='Six explicitly constrained graph constructors; no MSO implementation is exposed.',
    implementations=implementation_rows),indent=2)+'\n')
emit('FRAGMENT_REPORT.json',json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
