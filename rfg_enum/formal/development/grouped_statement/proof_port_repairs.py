"""Narrow, typed proof-position repairs for Mathlib-only Challenge generation.

Only the documented proof fields of Setoid, Fin and Subtype are replaced
by deliberate Challenge proof holes. Computed relations, values, binders,
targets and audit roots are not removed. The trusted Solution is unchanged.
"""
from pathlib import Path
import hashlib
import re

ROOT = Path(__file__).resolve().parent
SETOIDS = {
    'ReducibleFlow.Formal.sccSetoid',
    'ReducibleFlow.Formal.rootedFamilySetoid',
    'ReducibleFlow.Formal.graphFamilyPlainSetoid',
    'ReducibleFlow.Statement.ueeSetoid',
}
CONSTRUCTORS = {
    'ReducibleFlow.Statement.rotationOne': ('Fin.isLt', 'rotation_mod_bound'),
    'ReducibleFlow.Statement.rotationRegionReturn': ('Subtype.property', 'rotation_position_iterate'),
}


def digest(text):
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def auxiliary_proofs(owner, declarations):
    names = sorted(name for name, row in declarations.items()
        if name.startswith(owner+'._proof_') and row['kind'] == 'auxiliary_proof')
    assert names, ('Expected compiler-hoisted proposition proof', owner)
    assert all(declarations[name]['source_module'] == declarations[owner]['source_module'] for name in names)
    return names


def setoid_proof_hole(text, mask):
    lexical = mask(text)
    where = re.search(r'\bwhere\b', lexical)
    assert where and re.search(r':\s*Setoid\b', lexical[:where.start()])
    field = re.search(r'(?m)^([ \t]+)iseqv\s*:=', lexical)
    assert field and field.start() > where.end()
    # All four approved declarations put the Prop-valued field last.
    assert not re.search(r'(?m)^'+re.escape(field[1])+r'\w+\s*:=', lexical[field.end():])
    return text[:field.start()]+field[1]+'iseqv := by sorry\n'


def final_constructor_proof_hole(text, mask):
    lexical = mask(text)
    assignment = lexical.find(':=')
    assert assignment >= 0
    body = lexical[assignment+2:].strip()
    assert body.startswith('⟨') and body.endswith('⟩')
    offset = assignment+2
    while lexical[offset].isspace():
        offset += 1
    stack, comma = [], None
    pairs = {')': '(', ']': '[', '}': '{', '⟩': '⟨'}
    for index in range(offset, len(lexical)):
        char = lexical[index]
        if char in '([{⟨':
            stack.append(char)
        elif char in pairs:
            assert stack and stack.pop() == pairs[char]
        elif char == ',' and stack == ['⟨']:
            assert comma is None, 'Only the approved two-field constructors are supported'
            comma = index
    assert comma is not None and not stack
    # Copy the complete computed first component byte for byte.
    data_prefix = text[offset+1:comma]
    result = text[:offset]+'⟨'+data_prefix+', by sorry⟩\n'
    return result, digest(data_prefix)


def apply_repairs(selected, declarations, inputs, mask):
    repairs = []
    for owner in sorted(SETOIDS | set(CONSTRUCTORS)):
        if owner not in selected:
            continue
        declaration = selected[owner]
        assert declaration['kind'] == 'def' and declarations[owner]['kind'] == 'definition', owner
        before = declaration['text']
        auxiliary = auxiliary_proofs(owner, declarations)
        if owner in SETOIDS:
            after = setoid_proof_hole(before, mask)
            kind, evidence = 'Setoid.iseqv proposition field', 'proof_port_setoid_irrelevance'
            data_digest = None
        else:
            kind, expected_reference = CONSTRUCTORS[owner]
            assert expected_reference in before, owner
            after, data_digest = final_constructor_proof_hole(before, mask)
            evidence = ('proof_port_fin_irrelevance' if kind == 'Fin.isLt' else 'proof_port_subtype_irrelevance')
        declaration['text'] = after
        repairs.append(dict(owner=owner, kind=kind, original_sha256=digest(before),
            repaired_sha256=digest(after), unchanged_data_component_sha256=data_digest,
            retained_compiler_auxiliary_proofs=auxiliary,
            supporting_proof='ReducibleFlow.Statement.'+evidence))
    owner = 'ReducibleFlow.Formal.ElectionOriginalUniqueEntryEdge'
    if owner in selected:
        before = selected[owner]['text']
        # Native Lean parses this as arrow + `other`. Mathlib additionally
        # has `→o` OrderHom notation, so the same unspaced bytes lex differently.
        after, count = re.subn(r'→(?=other\b)', '→ ', before)
        if count:
            assert count == 1
            selected[owner]['text'] = after
            repairs.append(dict(owner=owner, kind='Native plain-arrow lexical disambiguation',
                original_sha256=digest(before), repaired_sha256=digest(after),
                supporting_proof='ReducibleFlow.Statement.proof_port_unique_entry_formula'))
    for name in ('build_program_interface_v5.py', 'proof_port_repairs.py'):
        inputs[name] = hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
    return repairs
