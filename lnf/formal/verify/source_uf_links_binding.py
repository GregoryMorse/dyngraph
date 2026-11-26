"""Bind the general UF saved-link correction dependency; caller remains partial."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse, ast, hashlib, json, re
from pathlib import Path
import source_uf_rejection_binding as preceding
from lnf_formal_layout import formal_root
F = formal_root(); R=F.parent.parent
MODULES=['SourceUfLinkCapture','SourceUfLinkRestore','SourceUfLinkRestoreBinding','SourceUfOperationsRestore']
def sha(data):return hashlib.sha256(data).hexdigest()
def products():
    previous=(F/'UF_REJECTION_SOURCE_BINDING.json').read_bytes()
    assert previous==(json.dumps(preceding.products(),indent=2)+'\n').encode(), 'Previous immutable binding differs'
    corrected=R/preceding.CORRECTED
    tree=ast.parse(corrected.read_text())
    templates={}
    for name in ['_snapshot_uf_insertion','_restore_uf_insertion']:
        node=preceding.function(tree,name)
        templates[name]={'lines':[node.lineno,node.end_lineno], 'ast_sha256':sha(ast.dump(node,include_attributes=False).encode())}
    sources={}; roots=[]
    for module in MODULES:
        data=(F/'LNF/Reducible'/(module+'.lean')).read_bytes()
        names=re.findall(r'^(?:structure|def|inductive|theorem)\s+(\w+)',data.decode(),re.M)
        assert len(names)==len(set(names))
        sources[module]={'sha256':sha(data),'proof_roots':['LNF.Reducible.DfsD3.'+n for n in names]}
        roots.extend(sources[module]['proof_roots'])
    return {'schema_version':1,'claim_id':'red:inline:snapshot_binding',
        'preceding_binding_sha256':sha(previous),'modules':sources,'proof_roots':roots,
        'prepared_source':preceding.CORRECTED,'prepared_source_sha256':sha(corrected.read_bytes()),
        'prepared_helper_templates':templates,
        'closed_clause':'Actual forest.values capture derives saved row/list contents, item identities, original parent/rank and native key coverage. Arbitrary finite actual finds and ordered unions preserve saved arrays. Literal current-row read/restore writes derive original parent/rank for every original forest entry; no unchanged after-state premise.',
        'before_domain':'Native forest dictionary with complete enumeration; Nodup enumeration only for once-per-key theorem. Capturing each entry requires its actual successful parent/rank reads. Duplicate item aliases permitted with consistency derived from capture.',
        'normal_execution_only':True,'whole_snapshot_binding_closed':False,'whole_D3_closed':False,
        'source_to_native_interpreter_refinement_complete':False,
        'residual':'Full17 capture before registration and old target binding; makeSet/new keys; forest identity/order restoration; DFS old row/value/alias restore; loop/scheduler data; graph and fresh keys; actual shared reject/caller both modes; legal D3 domains, D1/D2, totality, physical state and cost.',
        'review':'UF_REJECTION_SCOPE_REVIEW.md'}
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    data=(json.dumps(products(),indent=2)+'\n').encode();path=F/'UF_LINKS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(data)
    else:assert path.read_bytes()==data
    print('Preserved rejection binding and general saved-link source binding passed.')
if __name__=='__main__':main()
