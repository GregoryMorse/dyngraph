import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
import sys,json,inspect
from pathlib import Path
f=Path('lnf/formal');sys.path.insert(0,str(f.resolve()))
import inventory
source=inspect.getsource(inventory.render)
source=source.replace('outputs[f"{name}_LEDGER.md"] = "\\n".join(lines) + "\\n"','''with (Path('lnf/formal') / f"{name}_LEDGER.md").open('w') as out:
            for line in lines:
                out.write(line)
                out.write('\\n')''')
context=dict(vars(inventory));context['Path']=Path
exec(source,context)
with (f/'claims.json').open() as source:ledger=json.load(source)
context['render'](ledger)
print('Exact inventory renderer streamed under unchanged256MiB cap')
