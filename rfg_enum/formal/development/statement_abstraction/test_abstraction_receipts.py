"""Reject stale source, failed comparison and hidden statement imports."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root=Path(__file__).resolve().parent
fragment=root/'recognition' if (root/'recognition').exists() else root/'recognizer-fragment'
with tempfile.TemporaryDirectory(prefix='enum-receipt-test-') as directory:
    temporary=Path(directory)
    target=temporary/'recognition'
    shutil.copytree(fragment,target)
    checker=temporary/'verify_abstraction.py'
    shutil.copyfile(root/'verify_abstraction.py',checker)
    def run():
        return subprocess.run([sys.executable,'-B',str(checker)],capture_output=True,text=True).returncode
    assert run()==0
    source=target/'Challenge.lean'
    original=source.read_bytes()
    source.write_bytes(original+b'\n-- changed after certification\n')
    assert run()!=0
    source.write_bytes(original)
    report=target/'COMPARISON.json'
    original_report=report.read_bytes()
    report.write_bytes(original_report.replace(b'"success": true',b'"success": false'))
    assert run()!=0
    report.write_bytes(original_report)
    source.write_bytes(original+b'\nimport all Solution\n')
    assert run()!=0
print('PASS: valid receipts accepted; stale source, failed comparison and hidden project import rejected.')
