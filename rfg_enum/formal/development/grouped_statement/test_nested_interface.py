"""Small regression tests for section-local implicit-binder context extraction."""
from pathlib import Path
import ast
import importlib.machinery
import importlib.util
import re

root = Path(__file__).resolve().parent
formal = root.parent.parent
loader = importlib.machinery.SourceFileLoader('scope_test_syntax',
    str(formal/'evidence/migration/prepare_port.py.txt'))
spec = importlib.util.spec_from_loader(loader.name, loader)
syntax = importlib.util.module_from_spec(spec)
loader.exec_module(syntax)
tree = ast.parse((root/'build_nested_interface.py').read_text(encoding='utf-8'))
selected = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == 'declarations']
assert len(selected) == 1
environment = {'re': re, 'syntax': syntax, 'pattern': re.compile(r'(?m)^(?:@\[[^\n]*\]\s+)?'
    r'(?:(?:public|private|protected|noncomputable|unsafe|partial)\s+)*'
    r'(theorem|def|abbrev|structure|inductive|class|instance)\s+([^\s(:{]+)')}
exec(compile(ast.Module(body=selected, type_ignores=[]), '<tested scoped parser>', 'exec'), environment)
parse = environment['declarations']
fixture = '''module
@[expose] public section
namespace Example
universe u
variable {V : Type u}
section
variable {L R : Type}
def right : R → Sum L R := Sum.inr
end
section
variable {A B : Type}
def left : A → Sum A B := Sum.inl
end
noncomputable section
variable {Hidden : Type}
mutual
def twinFirst : Nat := 0
def twinSecond : Nat := 1
end
def inside (v : V) : V := v
end
public meta section
def metaSide (v : V) : V := v
end
def after (v : V) : V := v
/- section
variable {Fake : Type}
-/
theorem statement (v : V) : v=v := by rfl
end Example
end
namespace Other
def isolated (n : Nat) := n
end Other
'''
rows = parse(fixture)
assert rows['right']['context'] == 'universe u\nvariable {V : Type u}\nvariable {L R : Type}'
assert rows['left']['context'] == 'universe u\nvariable {V : Type u}\nvariable {A B : Type}'
assert rows['after']['context'] == 'universe u\nvariable {V : Type u}'
assert rows['statement']['context'] == rows['after']['context']
assert rows['isolated']['context'] == ''
assert rows['statement']['text'].endswith(':= by sorry\n')
assert 'Fake' not in rows['statement']['context']
assert 'Sum.inr' in rows['right']['text']
assert rows['twinFirst']['context'].endswith('variable {Hidden : Type}')
assert rows['twinSecond']['context'] == rows['twinFirst']['context']
assert rows['inside']['context'] == rows['twinFirst']['context']
assert rows['metaSide']['context'] == rows['after']['context']
print('Nested statement extraction: 12 regression checks passed.')
