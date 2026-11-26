"""Proof-only source ports exposed by the user-approved helper separation.

The frozen v5 repair and all its evidence stay unchanged. These additions
copy every computed field verbatim and require compiler-identified Prop
auxiliaries. The full native Solution and all principal roots are retained.
"""
from pathlib import Path
import hashlib
import re
from proof_port_repairs import apply_repairs as base_repairs
from proof_port_repairs import auxiliary_proofs, digest, setoid_proof_hole

ROOT = Path(__file__).resolve().parent
SETOIDS = {'ReducibleFlow.Formal.rootExitFamilySetoid', 'ReducibleFlow.Formal.permutationOrbitSetoid'}


def listing_proof_holes(text, mask):
    lexical = mask(text)
    where = re.search(r'\bwhere\b', lexical)
    assert where and re.search(r':\s*FiniteListing\b', lexical[:where.start()])
    fields = list(re.finditer(r'(?m)^([ \t]+)(elements|nodup|complete)\s*:=', lexical))
    assert [field[2] for field in fields] == ['elements', 'nodup', 'complete']
    assert len({field[1] for field in fields}) == 1
    prefix = text[:fields[1].start()]
    indent = fields[1][1]
    return prefix+indent+'nodup := by sorry\n'+indent+'complete := by sorry\n', digest(prefix)


def cycle_bound_hole(text):
    header, assignment, body = text.partition(':=')
    assert assignment and ': CycleVertices p' in header
    assert body.strip() == '⟨v.1,⟨(v.2.val+1)%v.1.1.val,Nat.mod_lt _ (cycle_vertex_positive p v)⟩⟩'
    original = 'Nat.mod_lt _ (cycle_vertex_positive p v)'
    prefix, proof, suffix = text.partition(original)
    assert proof and original not in suffix
    return prefix+'by sorry'+suffix, digest(prefix+'<Fin-bound-proof>'+suffix)


def apply_repairs(selected, declarations, inputs, mask):
    log = base_repairs(selected, declarations, inputs, mask)
    owners = SETOIDS | {'ReducibleFlow.Formal.sigmaListing', 'ReducibleFlow.Statement.cycleSuccessor'}
    for owner in sorted(owners & selected.keys()):
        declaration = selected[owner]
        assert declaration['kind'] == 'def' and declarations[owner]['kind'] == 'definition'
        auxiliary = auxiliary_proofs(owner, declarations)
        before = declaration['text']
        if owner in SETOIDS:
            after = setoid_proof_hole(before, mask)
            data_digest, kind = None, 'Setoid.iseqv proposition field'
            law = 'proof_port_setoid_irrelevance'
        elif owner.endswith('.sigmaListing'):
            after, data_digest = listing_proof_holes(before, mask)
            kind, law = 'FiniteListing.nodup/complete proposition fields', 'proof_port_listing_irrelevance'
        else:
            after, data_digest = cycle_bound_hole(before)
            kind, law = 'Nested Fin.isLt proposition field', 'proof_port_cycle_successor'
        declaration['text'] = after
        log.append(dict(owner=owner, kind=kind, original_sha256=digest(before),
            repaired_sha256=digest(after), unchanged_data_component_sha256=data_digest,
            retained_compiler_auxiliary_proofs=auxiliary,
            supporting_proof='ReducibleFlow.Statement.'+law))
    for name in ('build_program_interface_v6.py', 'registry_proof_port_repairs.py', 'RegistryProofPortLaws.lean'):
        inputs[name] = hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
    return log
