Traceback (most recent call last):
  File "/tmp/lnf-uf-preservation.py", line 19, in <module>
    before=oldjson(f/'claims.json');after=json.loads((f/'claims.json').read_text());assert len(after['claims'])==187
  File "/tmp/lnf-uf-preservation.py", line 5, in oldjson
    def oldjson(p): return json.loads(old(p))
  File "/usr/lib64/python3.9/json/__init__.py", line 341, in loads
    s = s.decode(detect_encoding(s), 'surrogatepass')
MemoryError
