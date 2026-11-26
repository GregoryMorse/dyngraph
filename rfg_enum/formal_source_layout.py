"""Recover an authenticated historical comparison input after a source split.

This establishes byte lineage, not a fresh verification of the modular layout.
The final Palomar statement cannot use these project imports to bypass its cap.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path

def historical_comparison_source(root: Path, name: str, expected_sha256: str) -> bytes:
    path=root/name
    receipt=root/'SOURCE_SPLIT.json'
    if name!='Challenge.lean' or not receipt.exists():
        data=path.read_bytes()
    else:
        split=json.loads(receipt.read_text(encoding='utf-8'))
        assert split['schema']=='enum_development_statement_split_v1'
        assert split['original_path']==name and split['original_sha256']==expected_sha256
        assert not split['palomar_statement_eligible']
        assert split['comparison_evidence_is_for_reconstructed_flat_source']
        assert hashlib.sha256(path.read_bytes()).hexdigest()==split['wrapper_sha256']
        bodies=[]
        previous_line=4
        for index,row in enumerate(split['parts'],1):
            assert row['path']==f'ChallengePart{index:02d}.lean'
            raw=(root/row['path']).read_bytes()
            assert hashlib.sha256(raw).hexdigest()==row['sha256'],row['path']
            assert raw.startswith(b'module\n') and len(raw.splitlines())<=10000
            assert row['original_first_line']==previous_line
            start,length=row['body_offset_bytes'],row['body_size_bytes']
            assert 0<=start<start+length<=len(raw)
            bodies.append(raw[start:start+length])
            previous_line=row['original_last_line']+1
        data=split['original_prefix'].encode('utf-8')+b''.join(bodies)
        assert len(data)==split['original_bytes']
        assert len(data.splitlines())==split['original_lines']
        frontend=json.loads((root.parents[1]/'evidence/SOURCE_SPLIT_FRONTEND_REPORT.json').read_text())
        assert frontend['kind']=='independent_statement_frontend_only' and frontend['success']
        assert '4.35.0-rc3' in frontend['compiler']
        assert '470d5ce1400764999581fd26d5d72b00d990b0f4' in frontend['compiler']
        assert frontend['original_flat_source_sha256']==expected_sha256
        wanted=[row['path'] for row in split['parts']]+['Challenge.lean']
        assert [command['source'] for command in frontend['commands']]==wanted
        assert all(command['exit_code']==0 for command in frontend['commands'])
        assert set(frontend['source_sha256'])==set(wanted)
        assert all(hashlib.sha256((root/name).read_bytes()).hexdigest()==digest
                   for name,digest in frontend['source_sha256'].items())
        assert int(frontend['limits']['memory.max'])<=8*1024**3
        assert frontend['limits']['memory.swap.max']=='0'
    assert hashlib.sha256(data).hexdigest()==expected_sha256,(name,'Changed historical comparison input')
    return data
