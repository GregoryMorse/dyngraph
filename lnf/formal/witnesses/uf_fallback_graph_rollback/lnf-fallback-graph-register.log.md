Traceback (most recent call last):
  File "/tmp/lnf-exhaustion-render.py", line 8, in <module>
    for name,content in inventory.render(ledger).items():
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/inventory.py", line 187, in render
    outputs[f"{name}_LEDGER.md"] = "\n".join(lines) + "\n"
MemoryError
Traceback (most recent call last):
  File "/tmp/lnf-fallback-graph-register.py", line 37, in <module>
    subprocess.run(['python3','/tmp/lnf-exhaustion-render.py'],check=True)
  File "/usr/lib64/python3.9/subprocess.py", line 528, in run
    raise CalledProcessError(retcode, process.args,
subprocess.CalledProcessError: Command '['python3', '/tmp/lnf-exhaustion-render.py']' returned non-zero exit status 1.
