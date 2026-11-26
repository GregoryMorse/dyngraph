"""Offline relocation controls; no compiler, counting run or remote job."""
from __future__ import annotations

import json
import ast
from pathlib import Path
from unittest.mock import patch

from rfg_enum import formal_evidence as evidence
from rfg_enum.make_supplement import public_formal_files
from rfg_enum.oeis_entry_proofs import catalogue_query_nodes


def rejected(expected_value_error=None):
    evidence.verified_port.cache_clear()
    try:
        evidence.verified_port()
    except AssertionError:
        pass
    except ValueError as error:
        if str(error) != expected_value_error:
            raise
    else:
        raise AssertionError('Damaged migrated evidence was accepted')
    finally:
        evidence.verified_port.cache_clear()


data=evidence.verified_port()
assert data['kernel']['modules']==3043
assert data['kernel']['complete_actual_axiom_audit']['unexpected_axioms']==0
assert len(data['comparison']['selected_theorems'])==1761
original_bytes=Path.read_bytes
target=evidence.FORMAL/'EquivariantElectionSCCAssemblyPart08.lean'


def changed_source(path):
    value=original_bytes(path)
    return value+b'\n-- changed after verification\n' if path==target else value


with patch.object(Path,'read_bytes',changed_source):
    rejected('Unbuilt or changed Lake source')

original_text=Path.read_text


def failed_kernel(path,*args,**kwargs):
    value=original_text(path,*args,**kwargs)
    if path.name=='CURRENT_KERNEL_REPORT.json':
        report=json.loads(value);report['success']=False;return json.dumps(report)
    return value


with patch.object(Path,'read_text',failed_kernel):
    rejected()


def changed_lineage(path,*args,**kwargs):
    value=original_text(path,*args,**kwargs)
    if path.name=='RELOCATION.json':
        receipt=json.loads(value);receipt['name_reconciliation_sha256']='0'*64
        return json.dumps(receipt)
    return value


with patch.object(Path,'read_text',changed_lineage):
    rejected()

evidence.verified_port()
core_path=evidence.FORMAL.parent/'core.py'
node=catalogue_query_nodes(core_path,'labeled_flat_strong')[0]
expected=ast.dump(node,include_attributes=False)
node.body=ast.Constant(value=0)
assert ast.dump(catalogue_query_nodes(core_path,'labeled_flat_strong')[0],include_attributes=False)==expected
files=list(public_formal_files())
names=[name for name,_ in files]
assert len(names)==len(set(names))
assert any(name.startswith('rfg_enum/formal/') for name in names)
assert not any(name.startswith('enum_paper/') for name in names)
assert not any(Path(name).suffix.lower() in {'.tex','.bib','.bbl','.pdf','.docx'} for name in names)
print('PASS current complete source/report bindings; changed source, failed kernel and altered lineage rejected.')
print('PASS manuscript-free enumeration artifact selection includes the authoritative Lean formalization.')
