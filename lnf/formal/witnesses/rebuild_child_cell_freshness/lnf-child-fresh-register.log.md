Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/source_rebuild_child_cell_freshness_binding.py", line 32, in <module>
    if __name__=='__main__':main()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/source_rebuild_child_cell_freshness_binding.py", line 28, in main
    output=products();path=FORMAL/'REBUILD_CHILD_CELL_FRESHNESS_SOURCE_BINDING.json'
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/source_rebuild_child_cell_freshness_binding.py", line 14, in products
    require(raw == expected, 'Preceding source binding changed: ' + name)
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/source_dfs_d3_binding.py", line 23, in require
    raise ValueError(description)
ValueError: Preceding source binding changed: WHOLE_REBUILD_SCOPED_PAYLOADS_SOURCE_BINDING.json
Traceback (most recent call last):
  File "/tmp/lnf-child-fresh-register.py", line 15, in <module>
    subprocess.run(['python3','-c',"import resource,os;resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2);os.execv('/usr/bin/python3',['python3','lnf/formal/source_rebuild_child_cell_freshness_binding.py','--write'])"],check=True)
  File "/usr/lib64/python3.9/subprocess.py", line 528, in run
    raise CalledProcessError(retcode, process.args,
subprocess.CalledProcessError: Command '['python3', '-c', "import resource,os;resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2);os.execv('/usr/bin/python3',['python3','lnf/formal/source_rebuild_child_cell_freshness_binding.py','--write'])"]' returned non-zero exit status 1.
