Caller non-tree deletion history source binding passed; whole scopes partial.
Traceback (most recent call last):
  File "/tmp/lnf-nontree-history-register.py", line 46, in <module>
    row['remaining']+='\n\n'+review;dump(f/'claims.json',ledger)
  File "/tmp/lnf-nontree-history-register.py", line 30, in dump
    def dump(path,data):path.write_text(json.dumps(data,indent=2)+'\n')
  File "/usr/lib64/python3.9/json/__init__.py", line 234, in dumps
    return cls(
  File "/usr/lib64/python3.9/json/encoder.py", line 202, in encode
    return ''.join(chunks)
MemoryError
