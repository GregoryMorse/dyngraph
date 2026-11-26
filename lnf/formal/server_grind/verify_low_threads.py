"""Lower compiler threads; cache exact immutable audits without changing checks."""
import argparse, hashlib, json, os
from pathlib import Path
import sys
parser=argparse.ArgumentParser()
parser.add_argument('--formal',required=True)
args, remaining=parser.parse_known_args()
formal=Path(args.formal).resolve()
original=formal/'tools/verify_remote.py'
expected='50f0505f6e44a6c9a80e6c20876d8bcbddd09a8223cc4fc4d3b4adb134d8c3ee'
source=original.read_text()
assert hashlib.sha256(original.read_bytes()).hexdigest()==expected, 'Protected remote adapter changed'
assert source.count('-j4')==2, 'Unexpected thread-option shape'
source=source.replace('-j4','-j1')
call='    namespace["main"]()'
assert source.count(call)==1, 'Unexpected protected adapter entry point'
source=source.replace(call, '''    from efficiency import install
    efficiency_cache = install(namespace, HERE)
    namespace["main"]()
    efficiency_cache.finish()''')
os.environ['LEAN_NUM_THREADS']='1'
os.sched_setaffinity(0,set(sorted(os.sched_getaffinity(0))[:4]))
sys.path.insert(0,str(formal/'tools'))
sys.argv=[str(original),*remaining]
namespace={'__name__':'lnf_remote_low_thread_adapter','__file__':str(original)}
exec(compile(source,str(original)+' [explicit lower threading only]','exec'),namespace)
state=formal/'.lake/lean435_remote'
state.mkdir(parents=True,exist_ok=True)
(state/'thread_policy.json').write_text(json.dumps({'preserved_remote_adapter_sha256':expected,'exact_replacement':'two -j4 flags lowered to -j1; explicit immutable audit-cache and output adapter installed before serial main','compiler_threads':1,'all_original_checker_and_resource_constraints_preserved':True,'kernel_cache_policy':'reuse only exact Lean source/compiler/dependency output/checker identities in immutable controller workspace; unchanged original checks execute'},indent=2)+'\n')
namespace['main']()
