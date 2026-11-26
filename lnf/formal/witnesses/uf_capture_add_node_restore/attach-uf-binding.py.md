import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('/tmp/lnf-uf-addnode-register.py');s=p.read_text()
pos=s.index("(f/'source_uf_capture_add_node_restore_binding.py').write_text(reader)")
extra='''reader=reader.replace('import source_caller_d3_current_outer_binding as preceding', 'import source_caller_d3_current_outer_binding as preceding\\nimport source_uf_add_node_outer_snapshot_binding as ufPreceding')
reader=reader.replace("    modules = ", "    ufName = 'UF_ADD_NODE_OUTER_SNAPSHOT_SOURCE_BINDING.json'\\n    ufRaw = (FORMAL / ufName).read_bytes()\\n    require(ufRaw == (json.dumps(ufPreceding.products(), indent=2) + '\\\\n').encode(), 'UF source predecessor changed')\\n    modules = ",1)
reader=reader.replace("{name: hashlib.sha256(raw).hexdigest()}", "{name: hashlib.sha256(raw).hexdigest(), ufName: hashlib.sha256(ufRaw).hexdigest()}")
reader=reader.replace('Versioned binding for actual registration clocks and constructed seed all17 outer reads/memory.', 'Versioned actual UF capture, complete registration and forest/link restore composition.')
'''
s=s[:pos]+extra+s[pos:]
p.write_text(s)
