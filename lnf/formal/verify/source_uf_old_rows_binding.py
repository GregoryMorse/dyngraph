"""Bind prepared old-row slice/clear/update blocks, preserving prior editions."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
import ast
import hashlib
import json
import re
from pathlib import Path
import source_uf_captured_rows_binding as preceding

from lnf_formal_layout import formal_root
F = formal_root()

def sha(data):
    return hashlib.sha256(data).hexdigest()

def products():
    previous = (F / 'UF_CAPTURED_ROWS_SOURCE_BINDING.json').read_bytes()
    assert previous == (json.dumps(preceding.products(), indent=2) + '\n').encode(), 'Preceding binding differs'
    source = (F / 'corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_bytes()
    helper = next(n for n in ast.parse(source).body if isinstance(n, ast.FunctionDef) and n.name == '_restore_uf_insertion')
    templates = {
        'child_rows': 'for n, row in child_rows.items(): row[:] = tsucc[n]\ntree.succ.clear()\ntree.succ.update(child_rows)\n',
        'interval_rows': 'for n, row in interval_rows.items(): row[:] = int_values[n]\nints.clear()\nints.update(interval_rows)\n',
    }
    blocks = {}
    for name, template in templates.items():
        expected = ast.parse(template).body
        index = next(i for i, n in enumerate(helper.body) if isinstance(n, ast.For)
                     and ast.dump(n, include_attributes=False) == ast.dump(expected[0], include_attributes=False))
        actual = helper.body[index:index + 3]
        dump = lambda nodes: '\n'.join(ast.dump(n, include_attributes=False) for n in nodes)
        assert dump(actual) == dump(expected), 'Prepared source block differs: ' + name
        blocks[name] = {'statement_count': 3, 'ast_sha256': sha(dump(actual).encode())}
    module = 'SourceUfOldRowsRestore'
    data = (F / 'LNF/Reducible' / (module + '.lean')).read_bytes()
    roots = ['LNF.Reducible.DfsD3.' + n for n in re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)', data.decode(), re.M)]
    return {
        'schema_version': 1, 'claim_id': 'red:inline:snapshot_binding',
        'preceding_binding_sha256': sha(previous), 'prepared_source_sha256': sha(source),
        'source_blocks': blocks, 'lean_module': module, 'lean_module_sha256': sha(data), 'proof_roots': roots,
        'closed_clause': 'Literal items/subscript/slice followed by clear/update recovers original row contents and dictionary references/native order. Capture-bound child and interval theorems derive row domains from ordinary BEFORE reads and actual capture. Repeated aliases permitted.',
        'domain': 'Finite normal restore block; saved dictionary/arrays protected at entry, target dictionary type, target/saved dictionary separation and native key completeness. No correct AFTER certificate. Protection and enclosing tuple/rebind/interleaved phases remain explicit caller obligations.',
        'whole_snapshot_binding_closed': False, 'whole_D3_closed': False,
        'physical_native_refinement_complete': False,
        'residual': 'Derive block entry frames from actual probe/restore prefixes, entire17 helper and forest/loop/scheduler/graph/fresh keys/shared rejection/caller; whole D3 domain review, D1/D2/accepted repair/totality/native/physical/cost.',
    }

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write', action='store_true')
    args = p.parse_args()
    data = (json.dumps(products(), indent=2) + '\n').encode()
    path = F / 'UF_OLD_ROWS_SOURCE_BINDING.json'
    if args.write:
        path.write_bytes(data)
    else:
        assert path.read_bytes() == data
    print('Prior bindings preserved; literal child/interval slice-clear-update blocks bound.')

if __name__ == '__main__':
    main()
