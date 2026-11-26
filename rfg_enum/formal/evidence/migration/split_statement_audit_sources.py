"""Reproduce the source split from its immutable pre-layout Git snapshot.

Usage: python split_statement_audit_sources.py REPOSITORY EMPTY_OUTPUT_FOLDER
Output must be outside the repository. No working proof or manuscript is edited.
"""
from __future__ import annotations
import hashlib
import importlib.machinery
import importlib.util
import json
from pathlib import Path
import re
import sys
import subprocess

repo=Path(sys.argv[1]).resolve()
stage=Path(sys.argv[2]).resolve()
if stage.is_relative_to(repo) or (stage.exists() and any(stage.iterdir())):
    raise ValueError('Use an empty output directory outside the repository')
stage.mkdir(parents=True,exist_ok=True)
INPUT_COMMIT='5a7d9454b39472de66b2b193d7b9caeaeef10aef'
def original_bytes(relative):
    return subprocess.check_output(['git','-c',f'safe.directory={repo.as_posix()}',
        '-C',str(repo),'show',INPUT_COMMIT+':'+str(relative).replace('\\','/')])
def sha(data):
    return hashlib.sha256(data).hexdigest()
def emit(relative,data):
    path=stage/relative
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(data if isinstance(data,bytes) else data.encode('utf-8'))
def record(relative,value):
    emit(relative,json.dumps(value,indent=2)+'\n')

recipe=repo/'rfg_enum/formal/evidence/migration/prepare_port.py.txt'
loader=importlib.machinery.SourceFileLoader('enum_port_split_recipe',str(recipe))
spec=importlib.util.spec_from_loader(loader.name,loader)
port=importlib.util.module_from_spec(spec)
loader.exec_module(port)

relative=Path('rfg_enum/formal/development/whole-paper-interface')
data=original_bytes(relative/'Challenge.lean')
source=data.decode('utf-8')
lines=source.splitlines(keepends=True)
imports_end=3
assert lines[0].strip()=='module'
assert all(line.startswith('public import Init.') for line in lines[1:imports_end])
chunks=port.split_body(source,imports_end,target=8750)
pieces=[]
previous=None
for index,(first,last,body,replay,closers) in enumerate(chunks,1):
    name=f'ChallengePart{index:02d}'
    prefix='module\n'+''.join(lines[1:imports_end])
    if previous:
        prefix+=f'public import {previous}\nimport all {previous}\n'
    prefix+='\n@[expose] public section\n'+replay
    content=(prefix+body+'\n'+closers).encode('utf-8')
    assert len(content.splitlines())<=9000
    emit(relative/(name+'.lean'),content)
    pieces.append(dict(path=name+'.lean',sha256=sha(content),
        body_offset_bytes=len(prefix.encode('utf-8')),body_size_bytes=len(body.encode('utf-8')),
        original_first_line=first+1,original_last_line=last,
        lines=len(content.splitlines())))
    previous=name
wrapper=(f'module\npublic import {previous}\n'
         '/-! Development-only modular statement. Not a Palomar-eligible Challenge:\n'
         'its transitive project imports and reconstructed statement size remain blockers. -/\n').encode('utf-8')
emit(relative/'Challenge.lean',wrapper)
reconstructed=''.join(lines[:imports_end]).encode('utf-8')+b''.join(
    (stage/relative/row['path']).read_bytes()[row['body_offset_bytes']:row['body_offset_bytes']+row['body_size_bytes']]
    for row in pieces)
assert reconstructed==data
record(relative/'SOURCE_SPLIT.json',dict(schema='enum_development_statement_split_v1',
    source_commit=INPUT_COMMIT,original_path='Challenge.lean',original_sha256=sha(data),
    original_prefix=''.join(lines[:imports_end]),original_lines=len(data.splitlines()),
    original_bytes=len(data),wrapper_sha256=sha(wrapper),parts=pieces,
    current_layout_kernel_verified=False,comparison_evidence_is_for_reconstructed_flat_source=True,
    palomar_statement_eligible=False))

# Audit commands are logically unchanged. Move the existing aliases once into
# a shared module, and keep each original #print directive in its original order.
for original,alias_module,part_prefix,wrapper_import_prefix in [
    ('lnf/formal/LNF/Audit.lean','LNF.AuditAliases','LNF/AuditPart','LNF.'),
    ('lnf/formal/witnesses/baseline_20261018/Audit.lean',None,
     'witnesses/baseline_20261018/AuditPart','witnesses.baseline_20261018.'),
]:
    raw=original_bytes(original)
    text=raw.decode('utf-8-sig')
    code=port.masked(text)
    aliases=[line for line in text.splitlines() if re.match(r'^abbrev\s',line)]
    commands=[line for line in text.splitlines() if line.startswith('#print axioms ')]
    other=[line for line in code.splitlines() if line.strip()
           and not line.startswith(('import LNF','abbrev ','#print axioms '))]
    assert not other,(original,other[:3])
    assert commands and len(commands)==len(set(commands))
    selected=[line.removeprefix('#print axioms ') for line in commands]
    metadata=dict(schema='complete_axiom_audit_split_v1',original_path=original,original_commit=INPUT_COMMIT,
        original_sha256=sha(raw),original_lines=len(raw.splitlines()),
        selector_count=len(selected),ordered_selectors_sha256=sha(('\n'.join(selected)+'\n').encode()),
        aliases_count=len(aliases),unchanged_aliases_sha256=sha(('\n'.join(aliases)+'\n').encode()),
        compiled_after_split=False,parts=[])
    if aliases:
        assert alias_module is not None
        alias_text='module\npublic import LNF\n\n@[expose] public section\n'+'\n'.join(aliases)+'\n'
        emit('lnf/formal/LNF/AuditAliases.lean',alias_text)
        metadata['alias_module']=dict(path='LNF/AuditAliases.lean',sha256=sha(alias_text.encode()))
    for index,start in enumerate(range(0,len(commands),6500),1):
        part=f'{part_prefix}{index:02d}.lean'
        imports=f'import all {alias_module}' if aliases else 'import LNF'
        content='module\n'+imports+'\n\n'+'\n'.join(commands[start:start+6500])+'\n'
        emit('lnf/formal/'+part,content)
        metadata['parts'].append(dict(path=part,sha256=sha(content.encode()),lines=len(content.splitlines())))
    part_modules=[row['path'].removesuffix('.lean').replace('/','.') for row in metadata['parts']]
    wrapper='module\n'+''.join('public import '+name+'\n' for name in part_modules)
    emit(original,wrapper)
    metadata['wrapper_sha256']=sha(wrapper.encode())
    metadata_path=Path(original).parent/'AUDIT_SPLIT.json'
    record(metadata_path,metadata)
    print(original,len(raw.splitlines()),'->',[(p['path'],p['lines']) for p in metadata['parts']],
          'selectors preserved:',len(selected))
print('Development Challenge:',len(data.splitlines()),'->',[(p['path'],p['lines']) for p in pieces])
